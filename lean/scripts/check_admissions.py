"""Match the reference catalogue to Lean declarations and their theorem dependencies.

Run after ProjectAxioms.lean. With --statements, ask Lean to print the actual
types, including the hypotheses supplied by surrounding sections.
This tests the entry format, coverage and identity of names. A bibliographic implication
must still be checked mathematically against the cited source.
"""
import argparse
import csv
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOGUE = ROOT / "External/admissions.md"
if not CATALOGUE.exists():
    CATALOGUE = ROOT.parent / "docs/knowledge/paper/admissions.md"
REPORT = ROOT / "verification"
RESULTS = {
    "Theorem 1.1": "Upq.theorem11",
    "Theorem 1.3": "Upq.theorem13",
    "Corollary 1.4": "Upq.corollary14",
}
COMPACT = {
    2: "Upq.Angular.Space.External.simple",
    3: "Upq.Angular.Space.External.highestLine",
    4: "Upq.Angular.Space.External.highestCopy",
    5: "Upq.Angular.Space.External.complete",
    6: "Upq.Angular.Space.External.dominance",
    7: "Upq.Angular.Space.External.pieri",
    8: "Upq.Angular.Space.External.permutation",
    9: "Upq.External.hcDifferential",
    10: "Upq.External.compactResolution",
    11: "Upq.External.compactPieri",
    12: "Upq.External.highestHom",
    13: "Upq.External.lowerCopy",
    14: "Upq.External.cartanProduct",
    15: "Upq.External.tensorWeyl",
    16: "Upq.External.integrateLower",
}
PROVED = {**COMPACT, 21: "Upq.External.inducedMultiplicity", 27: "Upq.External.adjacentFlags"}
LINK = re.compile(r"\*\*Lean declaration\.\*\* \[\x60([\w.]+)\x60\]\(([^#]+)#L(\d+)\)")
REPLACEMENTS = [
    *COMPACT.values(),
    "Upq.External.traceTheorem", "Upq.External.vectorCovectors",
    "Upq.External.inducedMultiplicity", "Upq.External.oscillator",
    "Upq.External.flagIntertwiners", "Upq.External.adjacentFlags",
    "Upq.Aq.External.compact_euler", "Upq.Aq.Pf.External.inductionFormulas",
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def catalogue():
    text = CATALOGUE.read_text("utf-8-sig")
    sections = re.split(r"^### (\d+)\. ", text, flags=re.M)
    labels = ["Assumption", "Lean declaration", "Reference", "Justification"]
    require(list(map(int, sections[1::2])) == list(range(1, 1 + len(sections[1::2]))), "Entry numbering changed")
    recorded = {}
    counts = dict(re.findall(r"^\| \[([^]]+)\]\([^)]*\)[^|]*\| (\d+) \|$", sections[0], re.M))
    for key, body in zip(sections[1::2], sections[2::2]):
        num = int(key)
        body = body.partition("\n## ")[0]
        fields = re.split(r"^\*\*([^*\n]+)\.\*\*", body, flags=re.M)
        require(fields[1::2] == labels, f"Expected {labels} in order in entry {num}")
        parts = dict(zip(labels, fields[2::2]))
        for label, value in parts.items():
            require(value.strip(), f"Empty {label} in entry {num}")
        require(re.search(r"\]\(https://", parts["Reference"]), f"Missing external source in entry {num}")
        require("[Printed type](" in parts["Lean declaration"], f"Missing printed type in entry {num}")
        refs = list(LINK.finditer(body))
        require(len(refs) == 1, f"Expected one axiom for entry {num}")
        link = refs[0]
        name, file, line = link.groups()
        source = (CATALOGUE.parent / file).resolve()
        require(source.is_relative_to(ROOT / "Upq"), f"Check path for {name}")
        decl = source.read_text("utf-8-sig").splitlines()[int(line)-1].split()
        require(decl[0] == "axiom" and name.endswith("." + decl[1]), f"{name} at {file}:{line}")
        require(name not in recorded, f"Repeated declaration {name}")
        recorded[name] = num
    count = sum(len(re.findall(r"^axiom ", f.read_text("utf-8-sig"), re.M))
                for f in [ROOT / "Upq.lean", *(ROOT / "Upq").rglob("*.lean")])
    require(count == len(recorded), "Unlisted project axiom")
    return recorded, counts


def check_dependencies(recorded, counts):
    with (REPORT / "theorems.tsv").open(encoding="utf-8-sig", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
        modules = {r["theorem"]: r["module"] for r in rows}
        table = {r["theorem"]: set(filter(None, r["assumptions"].split(", "))) for r in rows}
    printed = (REPORT / "dependencies.txt").read_text("utf-8-sig")
    for title, name in RESULTS.items():
        match = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", printed, re.M)
        require(match, f"Missing printed dependencies for {title}")
        axioms = {a.strip() for a in match[1].split(",")} - {"propext", "Classical.choice", "Quot.sound"}
        diff = axioms ^ table[name]
        require(not diff, f"{title} uses different axioms: {sorted(diff)}")
        require(counts.get(title) == str(len(axioms)), f"Incorrect catalogue count for {title}")
        print(title, len(table[name]))
    for version in ["characters", "degree", "explicit", "image", "roots", "spectrum"]:
        require(table["Upq.theorem13_" + version] == table["Upq.theorem13"],
                f"Different dependencies in Theorem 1.3 ({version})")
    require(table["Upq.weakly_fair_characters"] == table["Upq.theorem13"],
            "Different dependencies in the weakly fair formulation")
    require(set(recorded) == table["Upq.corollary14"] ==
            (table["Upq.theorem11"] | table["Upq.theorem13"]), "Check union of assumptions")
    require(all(name in table for name in PROVED.values()), "Missing former axiom as theorem")
    for num, name in PROVED.items():
        source = ROOT.joinpath(*modules[name].split(".")).with_suffix(".lean")
        decls = re.findall(r"^theorem\s+([\w.]+)", source.read_text("utf-8-sig"), re.M)
        require(any(name.endswith("." + decl) for decl in decls), f"Check {name} in {source}")
        if num != 27:
            require(not table[name], f"Unexpected project assumptions for {name}")
    require(table[PROVED[27]] == {"Upq.External.flag", "Upq.External.compactModel"},
            "Check the dependencies of adjacent flag exchange")
    for name in REPLACEMENTS:
        require(name in table, f"Missing derived theorem {name}")
        if not table[name]:
            print(name, "uses no project axioms")
            continue
        print(name, "uses entries", ", ".join(
            str(recorded[a]) for a in sorted(table[name], key=recorded.get)))


def write_statements(recorded):
    commands = ["import Upq", "set_option pp.proofs false"]
    commands += ["#print " + name for name in recorded]
    commands += ["#print axioms " + name for name in REPLACEMENTS]
    run = subprocess.run(["lean", "-j2", "--trust=0", "--stdin"], cwd=ROOT,
                         input="\n".join(commands) + "\n", encoding="utf-8", capture_output=True)
    require(not run.returncode, run.stdout + run.stderr)
    require("sorryAx" not in run.stdout, "Unexpected unproved dependency")
    for name in recorded:
        require(f"axiom {name}" in run.stdout, f"No axiom printed for {name}")
    text = "\n".join(line.rstrip() for line in run.stdout.splitlines()) + "\n"
    (REPORT / "axiom-statements.txt").write_text(text, encoding="utf-8", newline="\n")


def check_printed_types(recorded):
    lines = (REPORT / "axiom-statements.txt").read_text("utf-8-sig").splitlines()
    statements = "\n".join(lines)
    with (REPORT / "theorems.tsv").open(encoding="utf-8-sig", newline="") as f:
        table = {r["theorem"]: set(filter(None, r["assumptions"].split(", ")))
                 for r in csv.DictReader(f, delimiter="\t") if r["theorem"] in REPLACEMENTS}
    for name in REPLACEMENTS:
        m = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", statements, re.M)
        require(m, f"Missing axiom report for {name}")
        used = {a.strip() for a in m[1].split(",")} - {"propext", "Classical.choice", "Quot.sound"}
        require(used == table[name], f"Check printed assumptions for {name}")
    text = CATALOGUE.read_text("utf-8-sig")
    anchors = re.findall(r"\[Printed type\]\([^)]*axiom-statements\.txt#L(\d+)\)", text)
    require(len(anchors) == len(recorded), "Missing links to the printed types")
    for name, line in zip(recorded, anchors):
        require(lines[int(line)-1].startswith("axiom " + name + " :"),
                f"Check the link to the printed statement of {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--statements", action="store_true")
    args = parser.parse_args()
    recorded, counts = catalogue()
    check_dependencies(recorded, counts)
    if args.statements:
        write_statements(recorded)
    check_printed_types(recorded)
