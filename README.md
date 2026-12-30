# Trapa–Vogan Upq

A Lean formalization of the first-signature criterion and weakly fair
cohomological induction for $`U(p,q)`$. The numbering follows the
14 December 2026 manuscript. The principal results are **Theorems 1.1 and
1.3** and **Corollary 1.4**.

[Paper blueprint](Trapa-Vogan-Upq.md) · [Progress](progress.html) ·
[Admitted results and references](docs/knowledge/paper/admissions.md) ·
[Statement catalogue](MAIN_THEOREM_PRESERVATION.md) ·
[Local reading and build instructions](docs/publishing.md)

## Milestones

- [x] **M0** The algebraic pair for $`U(p,q)`$ and the compact multiplicity spaces.
- [x] **M1** Theorem 1.1, the first-signature criterion, relative to its stated external inputs.
- [x] **M2** Theorem 1.3, the weakly fair character presentation, relative to its stated external inputs.
- [x] **M3** Corollary 1.4, obtained from the two preceding results.

## Algebraic foundations

The [ambient category](lean/Upq/Statement.lean) is the
[ABPTV category of algebraic $`(\mathfrak g,K)`$-modules](https://github.com/kdwong/ABPTV/blob/main/lean/HarishChandra.md).
The [inducing presentation](lean/Upq/Aq/Induction.lean) uses
[FPP's normalized right derived induction](https://github.com/kdwong/FPP-Level-p/blob/main/lean/CohomologicalInduction.md).
The included [source revisions](lean/verification/foundations.tsv) record the
library modules used in verification.

## Scope of the proofs

| Result | Lean declaration | External assumptions |
| --- | --- | ---: |
| Theorem 1.1 | [Upq.theorem11](lean/Upq/Main.lean) | 27 |
| Theorem 1.3 | [Upq.theorem13](lean/Upq/Aq/Main.lean) | 31 |
| Corollary 1.4 | [Upq.corollary14](lean/Upq.lean) | 38 |

The [admitted results](docs/knowledge/paper/admissions.md) give the exact assertion and literature reference for each of the 38 external assumptions. The [verification record](lean/verification/README.md) gives the scope of the Lean checks. The [source comparison](lean/verification/reduction.md)
measures reductions since 26 December 2026 and accounts separately for the
earlier arguments on compact forms and principal symbols.

## Build

Use Lean 4.33.0 through Elan.

```sh
cd lean
lake build Upq
lake env lean --trust=0 Audit.lean
```

The [build instructions](docs/publishing.md) explain the dependency sources,
kernel replay, and local blueprint rendering.
