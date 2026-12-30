"""Compare Upq Lean sources with the 26 December checkpoint.

Run from the project root. The second archive contains only sources changed
in the separate work on symbols and compact forms. It is an overlay for
counting purposes. The fixed list records the files in the 29 December scan.
"""
import csv
import hashlib
import io
import json
import re
import sys
import zipfile
from collections import Counter
from pathlib import Path

PATTERN = re.compile(r"Representations|GKCoordinates|HarishChandra|[cC]oaction|[iI]nductionFunctor")
DECL = re.compile(
    r"^(?:(?:noncomputable|protected|private|@\[.*?\]|opaque|unsafe|scoped|local|nonrec|partial) )*"
    r"(theorem|lemma|def|abbrev|instance|structure|axiom|class|inductive|example)\b"
)
FIELDS = "files lines code setup headers proofs definitions characters".split()
OUT = Path("verification")


ORIGINAL = Path("checkpoints/Upq-20261226-151021-abptv-fpp.zip")
SUPPLEMENT = Path("checkpoints/Upq-20261229-supplemental-compact-symbols.zip")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources(path):
    with zipfile.ZipFile(path) as z:
        return {name: z.read(item).decode("utf-8-sig")
                for item in z.namelist() if (name := item.replace("\\", "/")) == "Upq.lean"
                or (name.startswith("Upq/") and name.endswith(".lean"))}


def count(s):
    return sum(bool(line.strip()) for line in s.splitlines())


def body(s):
    """Locate a top-level value, skipping binder defaults and let bindings."""
    # Equation alternatives here start with a bar and a space. An absolute
    # value at the start of a continued result type belongs to the statement.
    depth = 0
    for m in re.finditer(r":=|[({⟨\[\]⟩})]|\bwhere\b|\n +\|(?= )", s):
        if m[0] in "({⟨[":
            depth += 1
        elif m[0] in "])}⟩":
            depth -= 1
        elif m[0].startswith("\n"):
            return s[m.start():]
        elif depth == 0:
            if m[0] == ":=" and re.search(r"\bletI?\b[^\n;]*$", s[:m.start()]):
                continue
            return s[m.end():]
    return ""


def current_notation(s):
    return re.sub(r"\bGKModule\b", "Representations", s).replace(
        "IsHarishChandraModule G.algebraic.pair (G.algebraic.action X.coaction) X.action",
        "X.IsHarishChandra")


def measure(source, declarations=None):
    """Lexical counts for the declaration conventions of these Upq sources."""
    s = re.sub(r"/-.*?-/|--[^\n]*", lambda m: "\n" * m[0].count("\n"), source, flags=re.S)
    t = Counter(files=1, lines=len(source.splitlines()), code=count(s))
    lines = s.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if line[0].isalpha() or line[0] in "@#"]
    theorems = 0
    for i, j in zip(starts, starts[1:] + [len(lines)]):
        m = DECL.match(lines[i])
        if not m:
            continue
        decl = "".join(lines[i:j])
        value = body(decl)
        n = count(value)
        t["headers"] += count(decl) - n
        if m[1] in ("theorem", "lemma"):
            assert n, decl
            theorems += 1
            t["proofs"] += n
            t["characters"] += len("".join(value.split()))
            if declarations is not None:
                # Match only the written declaration, never infer equality of
                # section variables or definitions from a matching header.
                head = current_notation(decl[:-len(value)])
                key = " ".join(head.split())
                name = re.search(r"\b(?:theorem|lemma) +(\S+)", head)[1]
                assert key not in declarations, head
                declarations[key] = (name, i + 1, n)
        else:
            t["definitions"] += n
    assert theorems == len(re.findall(r"\b(?:theorem|lemma)\s+\w", s))
    t["setup"] = t["code"] - t["proofs"] - t["definitions"] - t["headers"]
    return t


def measured(files):
    declarations = {path: {} for path in files}
    data = {path: measure(s, declarations[path]) for path, s in files.items()}
    return data, declarations


def proof_changes(previous, current, fixed):
    """Separate body changes at matching headers from other reorganizations."""
    totals = Counter()
    with (OUT / "proof-bodies.tsv").open("w", encoding="utf-8", newline="") as f:
        out = csv.writer(f, delimiter="\t", lineterminator="\n")
        out.writerow(["path", "fixed", "name", "header", "line_before", "line_after",
                      "proof_before", "proof_after", "saving"])
        for path in sorted(previous.keys() | current.keys()):
            p, q = previous.get(path, {}), current.get(path, {})
            for head in sorted(p.keys() | q.keys()):
                name, i, a = p.get(head, ("", "", 0))
                other, j, b = q.get(head, ("", "", 0))
                relation = "matched" if a and b else "earlier only" if a else "revised only"
                out.writerow([path, int(path in fixed), name or other, relation, i, j, a, b, a - b])
                totals[relation] += a - b
    return totals


def external_statements(files):
    """Record explicit axiom statements, excluding surrounding section variables."""
    result = {}
    for s in files.values():
        t = re.sub(r"/-.*?-/|--[^\n]*", "", s, flags=re.S)
        for m in re.finditer(r"^axiom (\S+)[^\n]*(?:\n[ \t]+[^\n]+)*", t, re.M):
            name = m[1]
            if name in result:
                raise ValueError("Ambiguous external name " + name)
            result[name] = re.sub(r"\bGKModule\b", "Representations", " ".join(m[0].split()))
    return result


# Only the following replacements are admitted by this comparison.
# The two block assertions are restricted to their actual hypotheses.
# The other replacements are used in proofs of the former formulations.
# The map records permissible dependencies, not logical equivalences.
REVIEW = {
    "Upq.External.inducedMultiplicity": {
        "Upq.External.hcDifferential", "Upq.External.lowerCopy", "Upq.External.highestHom"},
    "Upq.External.traceTheorem": {"Upq.External.traceGenerators"},
    "Upq.External.vectorCovectors": {"Upq.External.contractionGenerators"},
    "Upq.External.lowestInQuotient": {"Upq.External.blockLowestInQuotient"},
    "Upq.Aq.External.partition": {"Upq.Aq.External.separatedPartition"},
    "Upq.External.oscillator": {"Upq.External.ordinaryFock"},
    "Upq.External.flagIntertwiners": {"Upq.External.compactModel"},
    "Upq.External.adjacentFlags": {"Upq.External.compactModel", "Upq.External.flag"},
    "Upq.Aq.External.compact_euler": {"Upq.Aq.External.blattnerCauchy"},
    "Upq.Aq.Pf.External.eulerInduction": {"Upq.Aq.Pf.External.cohomologicalEuler"},
    "Upq.Aq.Pf.External.inductionFormulas": {
        "Upq.Aq.Pf.External.compactCharacter", "Upq.Aq.Pf.External.principalCharacter",
        "Upq.Aq.Pf.External.cohomologicalEuler"},
}
REVIEW_STATEMENTS = {
    "traceGenerators": "5b634d7784b24b1724006622bc28f681310473865797a86a626df29f76a7edca",
    "External.contractionGenerators": "e313a5ec9ca20ca137b79b2ea4629ad8af39a7ae41421905bf59bbe7a5934980",
    "blockLowestInQuotient": "8b05fe35ad8fdc7ae4bbe1f69aed707e03f54ef131f5a4ca789ca4ee56605ac6",
    "External.separatedPartition": "b95c32a62057c9d7ea51c7ae9931dc0e8252983ac1f66335b0c865aa0d7b4d69",
    "External.blattnerCauchy": "5f599d1f4ae30630620e2647220f9037c415f5442fa6d431964eaec80c1fb887",
    "External.cohomologicalEuler": "5594e9100f6fd472bd879afae932c6b2f4c2ec5fcb67aae2a2db8b4f46fb4427",
    "External.compactCharacter": "92d2bb91a2e8783c5be9bc0d89cdec86a8bec79ba0f1115478936015dea5e145",
    "External.compactModel": "210fd7df4762d712037f61e07dac0c733867eb07e69a81260ed463284c7a8c9f",
    "External.ordinaryFock": "3cf49cec51f18cda62355d64860aa1c1e151a345bdadfb54c157b2cc8f2505eb",
    "External.principalCharacter": "b1d18d644534c47936788168cf7e17342dfd7810e5b90160d1d7ab7d3b271481",
}


def reviewed_inputs(removed):
    if not {"--review-references", "--review-six"}.intersection(sys.argv):
        return set()
    return {new for name in removed for new in REVIEW.get(name, ())}


def check_statements(old, current):
    previous, present = external_statements(old), external_statements(current)
    removed = {"compactSpectral", "reynolds", "adjointRational", "External.pbw"}
    revised = bool({"--review-references", "--review-six"}.intersection(sys.argv))
    if revised:
        for name in REVIEW:
            label = name[name.index("External."):]
            removed.add(label if label in previous else name.split(".")[-1])
    assert previous.keys() - present.keys() == removed
    assert present.keys() - previous.keys() == (set(REVIEW_STATEMENTS) if revised else set())
    renamed = "External.classification"
    assert previous.keys() >= {renamed} and len(present) == (37 if revised else 38)
    for key, statement in present.items():
        if revised and key in REVIEW_STATEMENTS:
            assert hashlib.sha256(statement.encode()).hexdigest() == REVIEW_STATEMENTS[key], key
        elif key == renamed:
            # Lean checks that FPP's predicate is precisely this existential in Audit.lean.
            old_parts = previous[key].split("∃ (B E : Type) (hB : CommRing B)")
            assert len(old_parts) == 2
            assert statement == old_parts[0] + "G.coords.InInducedSeries d X"
            assert previous[key][len(old_parts[0]):] in " ".join(Path("Audit.lean").read_text("utf-8-sig").split())
        elif statement != previous[key]:
            raise ValueError("Review the statement of " + key)
    print("Retained axiom statements agree up to notation and InInducedSeries:", len(present.keys() & previous.keys()))
    if revised:
        print("Separately checked the ten revised declarations against their recorded texts.")


def main():
    assert digest(ORIGINAL) == "72737c51374b9c7400e1b8670c61bbedf72a8340b24fb541b2b1b6babe37d343"
    assert digest(SUPPLEMENT) == "ccad2f65bd582918458f72975ba5f559223d306bbdd2a5fbdeabbfed307dd442"
    original = sources(ORIGINAL)
    extra = sources(SUPPLEMENT)
    now = {p.as_posix(): p.read_text("utf-8-sig")
           for p in [Path("Upq.lean"), *Path("Upq").rglob("*.lean")]}
    fixed = set((OUT / "selection.txt").read_text("utf-8").splitlines())
    assert len(fixed) == 187
    check_statements(original, now)
    for path in ("Upq.lean", "Upq/Main.lean", "Upq/Aq/Main.lean"):
        # The exported arguments and conclusions use the new foundations directly.
        former = current_notation(original[path])
        if former.splitlines() != now[path].splitlines():
            raise ValueError(f"Review changes to the exported results in {path}")
    print("The three concluding files agree after the two changes of notation.")
    first = {p for p, s in original.items() if PATTERN.search(s)}
    current = {p for p, s in now.items() if PATTERN.search(s)}
    a, old_headers = measured(original)
    additions, extra_headers = measured(extra)
    b = a | additions
    c, headers = measured(now)
    savings = proof_changes(old_headers | extra_headers, headers, fixed)
    assert sum(savings.values()) == (sum(x["proofs"] for x in b.values())
                                     - sum(x["proofs"] for x in c.values()))
    print("Proof savings after the separately recorded results", dict(savings))
    all_paths = a.keys() | b.keys() | c.keys()
    print("scope reference", *FIELDS)
    for scope, files in [("fixed", fixed), ("all", all_paths), ("current", current), ("initial", first)]:
        for label, data in [("dec26", a), ("with_extra", b), ("now", c)]:
            total = Counter()
            for path in files:
                total.update(data.get(path, {}))
            print(scope, label, *(total[k] for k in FIELDS))
    compact = {f"Upq/{n}.lean" for n in (
        "CompactNegative", "CompactPairing", "CompactSpectrum", "CompactTheory", "MultiplicityTrace")}
    assert compact <= extra.keys()
    for label, files in [("compact", compact), ("symbols", extra.keys() - compact)]:
        delta = Counter()
        for path in files:
            delta.update(b[path])
            delta.subtract(a.get(path, {}))
        print(label, "extra_delta", *(delta[k] for k in FIELDS))
    with (OUT / "reduction.tsv").open("w", encoding="utf-8", newline="\n") as f:
        cols = ["lines", "proofs", "definitions", "characters", "code", "headers", "setup"]
        print("path", "fixed", "current", *(f"{k}_{d}" for k in cols
              for d in ("dec26", "extra_delta", "now", "structural_saving")), sep="\t", file=f)
        for p in sorted(all_paths):
            row = [p, int(p in fixed), int(p in current)]
            for k in cols:
                x, y, z = (data.get(p, Counter())[k] for data in (a, b, c))
                row.extend([x, y - x, z, y - z])
            print(*row, sep="\t", file=f)

    if "--verified" in sys.argv:
        earlier, revised = dependencies(now)
        theorem_dependencies(earlier, revised, original, now, extra)
        references(a, b, c, fixed, current)


def check_selection(areas, fixed):
    """Reconstruct the earlier 29 December search when its checkpoint is available."""
    paused = Path("checkpoints/Upq-20261229-194707-paused-foundations.zip")
    if not paused.exists():
        print("Earlier search sizes taken from areas.tsv. The 29 December archive is absent.")
        return
    assert digest(paused) == "5260ea26f06228ad06a503c3678e5a528d53425a67e9ad48d243316fe9a400ed"
    with zipfile.ZipFile(paused) as z:
        after = sources(io.BytesIO(z.read("tmp/dec29/focus-0918.zip")))
        before = after | sources(io.BytesIO(z.read("tmp/dec29/common-before.zip")))
    for label, selection in [("before", before), ("after", after)]:
        assert {p for p, s in selection.items() if PATTERN.search(s)} == fixed
        for r in areas:
            if r["path"] in fixed:
                t = selection[r["path"]].replace("\r\n", "\n")
                assert len(t.splitlines()) == int(r[label + "_setup"]), r["path"]
                assert hashlib.sha256(t.encode()).hexdigest() == r[label + "_sha256"], r["path"]
    print("Confirmed all 187 paths and both 29 December counts against the archived sources.")

    # Three files outside common-before.zip were edited between the 17:09
    # declaration index and the 17:18 archive. Their final declarations still
    # have the indexed body lengths. Estimate the earlier totals by retaining
    # the suffix from each such declaration to the end of its file.
    index = OUT / "selection29.tsv"
    assert digest(index) == "cbb3a5cd20ceb875dcd8907d47d513b757823f6aa1fe9d6bece2f469baf60579"
    with zipfile.ZipFile(paused) as z:
        dates = {}
        for arc in ["focus-0918", "common-before"]:
            with zipfile.ZipFile(io.BytesIO(z.read(f"tmp/dec29/{arc}.zip"))) as files:
                dates.update({x.filename: x.date_time for x in files.infolist()})
    with index.open(encoding="utf-8", newline="") as stream:
        last = {r["path"]: r for r in csv.DictReader(stream, delimiter="\t")}
    assert last.keys() == {p for p in fixed if dates[p] > (2026, 12, 29, 17, 9, 2)}
    delta = 0
    for p, row in last.items():
        lines = before[p].splitlines(keepends=True)
        [j] = [i for i, line in enumerate(lines)
               if DECL.match(line) and f" {row['declaration']} " in line]
        end = next(i for i in range(j + 1, len(lines)) if lines[i][0].isalpha())
        assert lines[end].startswith("end")
        assert count(body("".join(lines[j:end]))) == int(row["body_lines"])
        shift = int(row["line_1709"]) - (j + 1)
        print(p, "inferred earlier length", len(lines) + shift, "archived", len(lines))
        delta += shift
    estimated = sum(len(before[p].splitlines()) for p in fixed) + delta
    print("Earlier selection assuming unchanged final declarations and endings", estimated)
    assert estimated == 28683



def references(a, b, c, fixed, current):
    """Report references found by Lean in declaration values, by mathematical subject."""
    def table(filename):
        with (OUT / filename).open(encoding="utf-8-sig", newline="") as stream:
            return list(csv.DictReader(stream, delimiter="\t"))

    areas = table("areas.tsv")
    subjects = {r["path"]: r["area"] for r in areas}
    assert set(subjects) == fixed | current and len(areas) == len(subjects)
    assert {r["path"] for r in areas if int(r["before_setup"])} == fixed
    check_selection(areas, fixed)
    for col in ("before_setup", "after_setup"):
        print("29 December", col, sum(int(r[col]) for r in areas if r["path"] in fixed))

    with zipfile.ZipFile(ORIGINAL) as z:
        old = json.loads(z.read("verification/algebraic.json").decode("utf-8-sig"))["sources"]
    new = json.loads((OUT / "algebraic.json").read_text("utf-8-sig"))["sources"]
    assert {r["module"]: r["checked_sha256"] for r in table("foundations.tsv")} == new

    def load(filename, paths, libs):
        result = {}
        for row in table(filename):
            m = row["module"].replace(".", "/") + ".lean"
            assert m in paths and row["library"] in libs, row
            result.setdefault(m, set()).add((row["library"], row["theorem"]))
        return result

    before = load("references26.tsv", a, old)
    after = load("references.tsv", c, new)

    def uses(paths, data):
        return [(p, lib, thm) for p in paths for lib, thm in data.get(p, ())]

    for scope, paths in (("project", a.keys() | c.keys()), ("fixed", fixed), ("fresh", current)):
        for when, data in (("dec26", before), ("now", after)):
            hits = uses(paths, data)
            print(scope, when, "module-theorem pairs", len(hits), "distinct names",
                  len({t for _, _, t in hits}), "project modules", len({p for p, _, _ in hits}),
                  dict(Counter(lib.split(".")[0] for _, lib, _ in hits)))

    with (OUT / "subjects.tsv").open("w", encoding="utf-8", newline="\n") as f:
        print("area", "fixed_paths", "remaining_paths", "lines_dec26", "lines_extra_delta",
              "lines_now", "proofs_dec26", "proofs_extra_delta", "proofs_now",
              "proofs_structural_saving", "references_dec26", "references_now", sep="\t", file=f)
        for name in sorted(set(subjects.values())):
            paths = {p for p in fixed if subjects[p] == name}
            x, y, z = (sum((d[p] for p in paths if p in d), Counter()) for d in (a, b, c))
            print(name, len(paths), z["files"], x["lines"], y["lines"] - x["lines"], z["lines"],
                  x["proofs"], y["proofs"] - x["proofs"], z["proofs"], y["proofs"] - z["proofs"],
                  len(uses(paths, before)), len(uses(paths, after)), sep="\t", file=f)


def axiom_sets(text):
    """Report all assumptions other than the three standard logical axioms."""
    text = text.replace("\r", "")
    usual = {"propext", "Classical.choice", "Quot.sound"}
    pairs = re.findall(r"'([^\n]+?)' depends on axioms:\s*\[([^]]*)\]", text)
    axioms = {n: {x.strip() for x in values.split(",")} - usual for n, values in pairs}
    for n in re.findall(r"'([^\n]+?)' does not depend on any axioms", text):
        axioms[n] = set()
    return axioms


def dependencies(now):
    """Compare what Lean reports for each audited declaration with December 26."""
    recorded = json.loads((OUT / "verified.json").read_text("utf-8-sig"))
    if {r["path"]: r["sha256"].lower() for r in recorded} != {p: digest(Path(p)) for p in now}:
        raise ValueError("The present sources differ from the verified sources.")
    manifest = json.loads((OUT / "algebraic.json").read_text("utf-8-sig"))
    assert manifest["audit"].lower() == digest(Path("Audit.lean"))
    with zipfile.ZipFile(ORIGINAL) as z:
        old = axiom_sets(z.read("verification/dependencies.txt").decode("utf-8-sig"))
        baseline = z.read("Audit.lean").decode("utf-8-sig")
    new = axiom_sets((OUT / "dependencies.txt").read_text("utf-8-sig"))
    for table, audit in ((old, baseline), (new, Path("Audit.lean").read_text("utf-8-sig"))):
        names = re.findall(r"^#print axioms (\S+)", audit, re.M)
        assert len(names) == len(table) and set(names) == set(table), set(names) ^ set(table)

    # The presentations are fields in FPP. Compare the actual constructions
    # in Realized as well as checking the three projections in Audit.lean.
    changed = {
        "Upq.Aq.Parabolic.restrictedPresentation": "Upq.Aq.Realized.ambientPresentation",
        "Upq.Aq.Parabolic.leviPresentation": "Upq.Aq.Realized.leviPresentation",
        "Upq.Aq.Parabolic.parabolicPresentation": "Upq.Aq.Realized.upperPresentation",
        "Upq.Aq.Central.cartan_spec": "ClassicalFPP.SectionFour.lowerCartanProjection_spec",
    }
    matched = {changed.get(n, n): n for n in old}
    assert len(matched) == len(old) and matched.keys() <= new.keys()
    rows, differences, additions = [], Counter(), set()
    for n, deps in sorted(new.items()):
        if n not in matched:
            rows.append(["", n, "new check", "", len(deps), "", "", ", ".join(sorted(deps))])
            continue
        m = matched[n]
        removed, added = old[m] - deps, deps - old[m]
        status = "changed" if removed or added else "same"
        differences[status] += 1
        additions.update(added - reviewed_inputs(removed))
        rows.append([m, n, status, len(old[m]), len(deps), ", ".join(sorted(removed)),
                     ", ".join(sorted(added)), ", ".join(sorted(deps))])
    with (OUT / "assumptions.tsv").open("w", encoding="utf-8", newline="\n") as f:
        print("dec26", "current", "external_sets", "before", "after", "removed",
              "added", "current_assumptions", sep="\t", file=f)
        for row in rows:
            print(*row, sep="\t", file=f)
    print("Audited", len(new), "matched", len(old), dict(differences), "unreviewed additions", additions)
    for label, table in (("December 26", old), ("current", new)):
        a, b, c = (table["Upq." + x] for x in ["theorem11", "theorem13", "corollary14"])
        print(label, "Theorem 1.1", len(a), "Theorem 1.3", len(b),
              "common", len(a & b), "Corollary 1.4", len(c), "union", len(a | b))
        assert c == a | b
    if additions:
        raise ValueError("Review additional hypotheses on previously audited declarations.")
    return old, new


def theorem_dependencies(older, present, old_files, new_files, supplement):
    """Compare project axioms in all public theorem declarations of a common name."""
    tables, routes = [], {}
    for file, audited, files in [("theorems26.tsv", older, old_files), ("theorems.tsv", present, new_files)]:
        data = {}
        with (OUT / file).open(encoding="utf-8", newline="") as f:
            for r in csv.DictReader(f, delimiter="\t"):
                name = r["theorem"]
                assert name not in data and r["module"].replace(".", "/") + ".lean" in files
                data[name] = set(filter(None, r["assumptions"].split(", ")))
                routes[name] = r["compact_resolution"]
        # Check the independent dependency traversal against Lean's #print axioms.
        common = audited.keys() & data.keys()
        assert len(common) >= 230
        for name in common:
            assert data[name] == audited[name], name
        print(file, len(data), "named theorems,", len(common), "agree with #print axioms")
        tables.append(data)
    before, after = tables
    common = before.keys() & after.keys()
    status = Counter()
    with (OUT / "theorem-changes.tsv").open("w", encoding="utf-8", newline="") as f:
        out = csv.writer(f, delimiter="\t", lineterminator="\n")
        out.writerow(["theorem", "before", "after", "removed", "added", "compact_resolution"])
        for name in sorted(common):
            a, b = before[name], after[name]
            if a == b:
                status["same"] += 1
                continue
            extra = (b - a) - reviewed_inputs(a - b)
            if extra:
                assert extra == {"Upq.External.compactResolution"}, (name, extra)
                assert routes[name] == "via Compact.reynolds", name
                status["via Compact.reynolds"] += 1
            elif b - a:
                status["revised external inputs"] += 1
            else:
                status["reduced"] += 1
            out.writerow([name, len(a), len(b), ", ".join(sorted(a - b)),
                          ", ".join(sorted(b - a)), routes[name]])
    # The lifting argument is in the separately counted supplement.
    for name in ["CompactInvariants", "Symbols", "Density"]:
        path = f"Upq/{name}.lean"
        earlier = supplement[path]
        if name == "Density":
            earlier = earlier.replace("(ht a b hab x).symm", "(ht ⟨(a,b),hab⟩ x).symm")
        assert earlier.split() == new_files[path].split()
    print("Theorem names in common", len(common), dict(status))


if __name__ == "__main__":
    main()
