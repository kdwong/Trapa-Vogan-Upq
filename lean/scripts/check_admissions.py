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
UNCONDITIONAL = [
    "Upq.Angular.Space.External.simple",
    "Upq.Angular.Space.External.highestLine",
    "Upq.Angular.Space.External.highestCopy",
    "Upq.Angular.Space.External.complete",
    "Upq.Angular.Space.External.dominance",
    "Upq.Angular.Space.External.pieri",
    "Upq.Angular.Space.External.permutation",
    "Upq.External.hcDifferential",
    "Upq.External.compactResolution",
    "Upq.External.compactPieri",
    "Upq.External.highestHom",
    "Upq.External.lowerCopy",
    "Upq.External.cartanProduct",
    "Upq.External.tensorWeyl",
    "Upq.External.integrateLower",
    "Upq.External.inducedMultiplicity",
    "Upq.Invariant.schur_weyl",
    "Upq.External.traceGenerators", "Upq.External.traceTheorem",
    "Upq.External.contractionGenerators", "Upq.External.vectorCovectors",
    "Upq.UnitaryPair.Flag.lowest_iff",
    "Upq.Aq.BlockInduction.dominates", "Upq.Aq.Blocks.centered_of_lowest",
    "Upq.Aq.Nest.Compatible.comparison",
    "Upq.Aq.Nest.Compatible.concentrated",
    "Upq.Aq.External.inductionInStages",
    "Upq.Aq.Rectangular.cauchy", "Upq.Aq.Rectangular.cauchy_product",
    "Upq.CompactCharacter.weyl", "Upq.CompactCharacter.levi_denominator",
    "Upq.Aq.Pf.Refine.dual_weyl", "Upq.Aq.Pf.Refine.weyl_basis",
    "Upq.Aq.Pf.Refine.rootPartition_stable", "Upq.Aq.Pf.Refine.FiniteBlattner.formula",
    "Upq.Aq.Pf.WeylTensor.euler_exact",
    "Upq.Aq.Pf.WeylTensor.euler_extension",
    "Upq.Aq.Pf.WeylTensor.induction_bound",
    "Upq.Aq.Pf.WeylTensor.Constituents.unique",
    "Upq.Aq.Pf.Matching.induced",
    "Upq.Aq.Pf.WeylTensor.invariant_inducing",
    "Upq.Aq.Pf.WeylTensor.regular_span",
    "Upq.Aq.Pf.WeylTensor.basis_representation",
    "Upq.Aq.Pf.WeylTensor.EulerOperation.spectrum",
    "Upq.Aq.Pf.Isotropic.PrincipalSeries.induction",
]
EXPECTED = {
    "Upq.External.flag": {"Upq.External.compactModel"},
    "Upq.External.flagIntertwiners": {"Upq.External.compactModel"},
    "Upq.External.adjacentFlags": {"Upq.External.compactModel"},
    "Upq.UnitaryPair.Flag.lowest_quotients": {"Upq.External.standardGeneration"},
    "Upq.Datum.block_inequalities": {"Upq.Aq.External.classification"},
    "Upq.Aq.External.blattnerCauchy": {"Upq.Aq.External.blattner"},
    "Upq.Aq.External.compact_euler": {"Upq.Aq.External.blattner"},
    "Upq.Aq.Pf.External.principalSeries": {"Upq.External.compactModel"},
    "Upq.Aq.Pf.finite_tests": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.spectral_length": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.WeylTensor.finite_euler": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.WeylTensor.euler_congr": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.WeylTensor.FiniteInduction.invariant": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.WeylTensor.FiniteInduction.expansion": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.External.compactCharacter": {
        "Upq.Aq.External.classification", "Upq.Aq.Pf.External.finiteBlattner"},
    "Upq.External.oscillator": {"Upq.External.ordinaryFock"},
    "Upq.Datum.lowest_unique": {"Upq.Aq.External.classification"},
    "Upq.Datum.principal_series": {
        "Upq.External.compactModel", "Upq.External.standardGeneration",
        "Upq.Aq.External.classification", "Upq.Aq.External.methodII"},
    "Upq.Aq.Pf.formulas": {
        "Upq.External.compactModel", "Upq.Aq.External.trapa",
        "Upq.Aq.External.classification", "Upq.Aq.Pf.External.finiteBlattner"},
}
# These are definitions. Lean prints their assumptions separately from the theorem table.
CONSTRUCTIONS = {
    "Upq.Aq.Pf.WeylTensor.exteriorOperation": set(),
    "Upq.Aq.Pf.WeylTensor.EulerOperation.induction": set(),
    "Upq.Aq.Pf.WeylTensor.FiniteInduction.operation": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.External.cohomologicalEuler": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.External.eulerInduction": {"Upq.Aq.External.classification"},
    "Upq.Aq.Pf.External.leviCharacters": {"Upq.Aq.External.classification", "Upq.Aq.External.trapa"},
}
REPLACEMENTS = [*UNCONDITIONAL, *EXPECTED, *CONSTRUCTIONS]
LINK = re.compile(r"\*\*Lean\.\*\* \[External assumption\]\(([^#]+)#L(\d+) \x22([\w.]+)\x22\)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def catalogue():
    text = CATALOGUE.read_text("utf-8-sig")
    sections = re.split(r"^### (\d+)\. ", text, flags=re.M)
    notes = CATALOGUE.with_name("Justification.md").read_text("utf-8-sig")
    justifications = {h.lower().replace(" ", "-") for h in re.findall(r"^##+ (.+)$", notes, re.M)}
    labels = ["Statement", "References", "Lean"]
    require(list(map(int, sections[1::2])) == list(range(1, 1 + len(sections[1::2]))), "Entry numbering changed")
    recorded = {}
    counts = dict(re.findall(r"^\| \[([^]]+)\]\([^)]*\)[^|]*\| (\d+) \|$", sections[0], re.M))

    def assumptions():
        for key, body in zip(sections[1::2], sections[2::2]):
            body = body.partition("\n## ")[0]
            parts = re.split(r"^#### \(([a-z])\) ", body, flags=re.M)
            if len(parts) == 1:
                yield key, body
            else:
                require(parts[1::2] == ["a", "b"], f"Check subheadings in entry {key}")
                for part, statement in zip(parts[1::2], parts[2::2]):
                    yield f"{key}({part})", statement

    for num, body in assumptions():
        fields = re.split(r"^\*\*([^*\n]+)\.\*\*", body, flags=re.M)
        require(fields[1::2] == labels, f"Expected {labels} in order in entry {num}")
        parts = dict(zip(labels, fields[2::2]))
        for label, value in parts.items():
            require(value.strip(), f"Empty {label} in entry {num}")
        require(re.search(r"\]\(https://", parts["References"]), f"Missing external source in entry {num}")
        require("[Printed type](" in parts["Lean"], f"Missing printed type in entry {num}")
        refs = list(LINK.finditer(body))
        require(len(refs) == 1, f"Expected one axiom for entry {num}")
        link = refs[0]
        file, line, name = link.groups()
        citations = parts["References"].strip().splitlines()
        require(all(re.fullmatch(r"- .+, \[\*.+\*\]\(https://[^)]+\), .+\(\d{4}\).+\.", c)
                    for c in citations), f"Check bibliographic details in entry {num}")
        target = re.search(r"\[Justification\]\(Justification.md#([a-z0-9-]+)\)", parts["Lean"])
        require(target and target[1] in justifications, f"Check justification for entry {num}")
        source = (CATALOGUE.parent / file).resolve()
        require(source.is_relative_to(ROOT / "Upq"), f"Check path for entry {num}")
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
    for name in UNCONDITIONAL:
        require(name in table and not table[name], f"Expected {name} without project axioms")
    for name, allowed in EXPECTED.items():
        require(table.get(name) == allowed, f"Check dependencies of {name}: {table.get(name)}")
    require(all(set(deps) <= set(recorded) for deps in table.values()), "Unknown project axiom")
    for name in [*UNCONDITIONAL, *EXPECTED]:
        require(name in table, f"Missing derived theorem {name}")
        if not table[name]:
            print(name, "uses no project axioms")
            continue
        print(name, "uses entries", ", ".join(
            recorded[a] for a in recorded if a in table[name]))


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
    table.update(CONSTRUCTIONS)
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
