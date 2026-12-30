# Verification

Lean 4.33.0 checked 1,143 Upq modules and [Audit.lean](../Audit.lean).
Independent kernel replay checked 15,846 project declarations and 8,531
library declarations in their transitive dependency closure. The record
distinguishes the [Lean source digests](verified.json), [library sources](foundations.tsv),
[external axioms](dependencies.txt), and [kernel check](replay.txt). The [admitted results and references](../../docs/knowledge/paper/admissions.md) identify each project axiom and its role.

| Record | Contents |
| --- | --- |
| [Comparison report](reduction.md) | Changes in the proofs and their lengths since 26 December 2026 |
| [External hypotheses](assumptions.tsv) | Comparison on the 239 previously audited declarations and 42 additional checks |
| [Theorem dependencies](theorem-changes.tsv) | Changes among intermediate theorem declarations with the same name |
| [Library references](references.tsv) | Direct references to named library theorems in project declaration values |
| [Source lengths](reduction.tsv) | Counts of source and proof lines, by file |

The comparison can be reproduced with `python -B scripts/compare_proofs.py --verified`
from `lean/` after placing the 26 December baseline and the 29 December
compact-forms and symbols supplement in `lean/checkpoints/`. The optional
29 December pause archive verifies the reconstruction of the earlier
187-path selection. The script gives the archive names and checks their
SHA-256 digests. These historical comparison archives are held separately.

The [library diagnostic](replay-library-diagnostic.txt) records the stale
compiled file found during a broader check of the original working
environment. The source of the affected theorem compiles successfully.
This repository supplies the source files and the checked proof record.
