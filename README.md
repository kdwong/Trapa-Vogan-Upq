# Trapa–Vogan Upq

A Lean formalization of the first-signature criterion and weakly fair
cohomological induction for $`U(p,q)`$. The numbering follows the
14 December 2026 manuscript. The principal results are **Theorems 1.1 and
1.3** and **Corollary 1.4**.

[Paper blueprint](Trapa-Vogan-Upq.md) · [Progress](progress.html) ·
[Assumptions and references](docs/knowledge/paper/admissions.md) ·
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
| Theorem 1.1 | [Upq.theorem11](lean/Upq/Main.lean) | 9 |
| Theorem 1.3 | [Upq.theorem13](lean/Upq/Aq/Main.lean) | 16 |
| Corollary 1.4 | [Upq.corollary14](lean/Upq.lean) | 17 |

The [eleven entries](docs/knowledge/paper/admissions.md) state the seventeen
assumptions and give their references. The [justifications](docs/knowledge/paper/Justification.md)
specify which conclusions require further identifications.
The [printed statements](lean/verification/axiom-statements.txt) and
[dependency table](docs/knowledge/paper/dependence.md) give the exact hypotheses.
The two theorems share eight assumptions. The oscillator representation enters
only the proof of Theorem 1.1 and the resulting corollary.

The [existence of block parameters](lean/Upq/Aq/ThetaClassification.lean#L58),
[real induction with compact residual factor](lean/Upq/Aq/MethodII.lean#L21) and
[induction of the designated constituent](lean/Upq/Aq/InductionByStages.lean#L18)
are proved in Lean from the stated assumptions. Two isomorphisms of full standard
modules remain external, in entries 5 and 6(b).

The [trace theorem](lean/Upq/TraceTheorem.lean) and the
[contraction theorem](lean/Upq/VectorCovectors.lean) follow from
[Schur–Weyl duality](lean/Upq/TensorCommutant.lean), proved in Lean.
The compact highest weight proofs use
[Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632/TauCeti/Algebra/Lie/GeneralLinear).
[Induction in stages](lean/Upq/Aq/Transitivity.lean#L53) for determinant
characters with concentrated inner cohomology is proved in Lean.
For Theorem 1.3 the [Euler class of cohomological induction](lean/Upq/Aq/EulerOperation.lean)
is constructed from the block classification. The [tensor identity for real
induction](lean/Upq/Aq/RealEuler.lean) uses the compact picture of the principal series.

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
