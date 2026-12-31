# Verification

Lean 4.33.0 rechecked the 30 new or modified Upq files, the three principal
files and [Audit.lean](../Audit.lean). The other modules retained their
previously checked proofs, with matching source and compiled file digests.
The dependency reports were recomputed from the proof terms, disregarding
previously stored Upq axiom lists. The [independent enumeration](../scripts/ProjectAxioms.lean)
records the project assumptions of [6,887 named theorems](theorems.tsv).
The [catalogue check](../scripts/check_admissions.py) verifies that entries
2–8 have none and that entries 11–13 use only entry 10.

Independent kernel replay checked 16,388 project declarations across 1,160 modules and 8,554
library declarations in their transitive dependency closure. The record
distinguishes the [Lean source digests](verified.json), [library sources](foundations.tsv),
[external axioms](dependencies.txt), and [kernel check](replay.txt). The [admitted results and references](../../docs/knowledge/paper/admissions.md) identify each project axiom and its role.

The comparison tables refer to the revision [preceding the ten highest weight proofs](https://github.com/kdwong/Trapa-Vogan-Upq/tree/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/verification). For current dependencies use [theorems.tsv](theorems.tsv) and [dependencies.txt](dependencies.txt).

| Record | Contents |
| --- | --- |
| [Comparison report](reduction.md) | Changes in the proofs and their lengths since 26 December 2026 |
| [Printed statements](axiom-statements.txt) | Actual axiom types and the dependencies of 18 derived results |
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
