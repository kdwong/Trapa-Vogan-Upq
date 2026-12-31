# Trapa–Vogan Upq

A Lean formalization of the first-signature criterion and weakly fair
cohomological induction for $`U(p,q)`$. The numbering follows the
14 December 2026 manuscript. The principal results are **Theorems 1.1 and
1.3** and **Corollary 1.4**.

[Paper blueprint](Trapa-Vogan-Upq.md) · [Progress](progress.html) ·
[Admitted results and references](docs/knowledge/paper/admissions.md) ·
[Deductions from the external theorems](docs/knowledge/paper/Justification.md) ·
[Statement catalogue](MAIN_THEOREM_PRESERVATION.md) ·
[Local reading and build instructions](docs/publishing.md)

## Milestones

- [x] **M0** The algebraic pair for $`U(p,q)`$ and the compact multiplicity spaces.
- [x] **M1** Theorem 1.1, the first-signature criterion, relative to the listed assumptions.
- [x] **M2** Theorem 1.3, the weakly fair character presentation, relative to the listed assumptions.
- [x] **M3** Corollary 1.4, obtained from the two preceding results.

## Algebraic foundations

The [ambient category](lean/Upq/Statement.lean) is the
[ABPTV category of algebraic $`(\mathfrak g,K)`$-modules](https://github.com/kdwong/ABPTV/blob/main/lean/HarishChandra.md).
The [inducing presentation](lean/Upq/Aq/Induction.lean) uses
[FPP's normalized right derived induction](https://github.com/kdwong/FPP-Level-p/blob/main/lean/CohomologicalInduction.md).
The included [source revisions](lean/verification/foundations.tsv) record the
library modules used in verification.

## Scope of the proofs

| Result | Lean declaration | Project axioms |
| --- | --- | ---: |
| Theorem 1.1 | [Upq.theorem11](lean/Upq/Main.lean) | 10 |
| Theorem 1.3 | [Upq.theorem13](lean/Upq/Aq/Main.lean) | 18 |
| Corollary 1.4 | [Upq.corollary14](lean/Upq.lean) | 22 |

The [catalogue of assumptions](docs/knowledge/paper/admissions.md) distinguishes
published results from the additional identifications assumed in Lean.
The [statements printed by Lean](lean/verification/axiom-statements.txt)
include the implicit hypotheses. The 22 entries correspond one-to-one
to these axioms. The [proved results](docs/knowledge/paper/Justification.md#compact-representation-theorems)
include all fifteen highest weight and compact representation statements
of the original review. They use no project axioms. The proofs use
[Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632/TauCeti/Algebra/Lie/GeneralLinear),
the ABPTV category of Harish–Chandra modules and the FPP compact coordinates.
The existence of the [standard algebraic pair](lean/Upq/StandardPair.lean#L9)
remains an assumption.
References to the manuscript locate arguments within the text being
formalized. The [logical dependencies](docs/knowledge/paper/dependence.md)
explain how both proofs use Theorem 18.1 and which direction of Theorem 1.3
comes from weakly fair unitarity.

The [verification record](lean/verification/README.md) gives the scope of the
Lean checks. The [source comparison](lean/verification/reduction.md)
compares the 26 December 2026 proofs with those preceding the highest weight proofs and accounts separately for the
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
