# Verification

Lean 4.33.0 checked the [1,678 project modules](verified.json) and
[Audit.lean](../Audit.lean). The [kernel replay](replay.txt) checked
22,918 project declarations and 9,153 library declarations in their
transitive dependencies. It inspected 2,030 foundation modules and 88 supporting
modules. No checked declaration uses any of the 33 omitted declarations.

The [catalogue](../../docs/knowledge/paper/admissions.md) groups 17 external assumptions in 11 entries.
The [dependency report](dependencies.txt) and [printed statements](axiom-statements.txt)
were recomputed from the proof terms, disregarding stored Upq axiom lists.
An [independent enumeration](../scripts/ProjectAxioms.lean) gives the assumptions of
[9,068 named theorems](theorems.tsv). The [catalogue check](../scripts/check_admissions.py)
compares the two reports and checks the dependencies of
[304 further results and constructions](axiom-statements.txt#L123).
Of these, 249 theorems and 11 constructions require no project axioms.

In the included library sources, two comments use revised mathematical notation.
The [library table](foundations.tsv) marks these two rows and gives both digests.
Lean checked both versions. The kernel replay with the included sources gave the same
declarations, and the independent calculation reproduced the full dependency table.

The comparison tables refer to the revision [preceding the fifteen compact representation proofs](https://github.com/kdwong/Trapa-Vogan-Upq/tree/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/verification). For current dependencies use [theorems.tsv](theorems.tsv) and [dependencies.txt](dependencies.txt).

| Record | Contents |
| --- | --- |
| [Comparison report](reduction.md) | Changes in the proofs and their lengths since 26 December 2026 |
| [Printed statements](axiom-statements.txt) | Actual axiom types and the dependencies of 304 results and constructions |
| [External hypotheses](assumptions.tsv) | Comparison on the 239 previously audited declarations and 42 additional checks |
| [Theorem dependencies](theorem-changes.tsv) | Changes among intermediate theorem declarations with the same name |
| [Library references](references.tsv) | Direct references to named library theorems in project declaration values |
| [Source lengths](reduction.tsv) | Counts of source and proof lines, by file |

The [catalogue check](../scripts/check_admissions.py) verifies the declaration links and the three totals in the catalogue. For each principal result it compares the full set of project axioms in [Lean's printed report](dependencies.txt) with the [theorem dependencies](theorems.tsv). From `lean/`, after building the project, run the following commands.

```sh
lake env lean --trust=0 --run scripts/ProjectAxioms.lean verification/theorems.tsv
lake env python -B scripts/check_admissions.py --statements
```

The check identifies missing declarations, stale source locations and incorrect attributions to the principal results. The mathematical scope of a citation requires a separate reading of the cited result.

At that earlier revision the comparison can be reproduced with `python -B scripts/compare_proofs.py --review-references --verified`
from `lean/` after placing the 26 December baseline and the 29 December
compact-forms and symbols supplement in `lean/checkpoints/`. The optional
29 December pause archive verifies the reconstruction of the earlier
187-path selection. The script gives the archive names and checks their
SHA-256 digests. These historical comparison archives are held separately.

The [library diagnostic](replay-library-diagnostic.txt) records the stale
compiled file found during a broader check of the original working
environment. The source of the affected theorem compiles successfully.
This repository supplies the source files and the checked proof record.
