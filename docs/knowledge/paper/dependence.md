# Logical dependence of the principal results

Theorems 1.1 and 1.3 both use Theorem 18.1 for lists. Neither uses the other.
Corollary 1.4 combines the two equivalences.

## Which assumptions are used

The numbers below refer to the [catalogue of assumptions](admissions.md).
They include hypotheses used through intermediate theorems.

| Scope | Entries | Number of assumptions |
| --- | --- | ---: |
| Both theorems | 1, 2(a), 2(b), 3(a), 3(b), 4(a), 5, 6(a) | 8 |
| Theorem 1.1 only | 11 | 1 |
| Theorem 1.3 only | 4(b), 6(b), 7(a), 7(b), 8, 9, 10(a), 10(b) | 8 |

All eight formulations of Theorem 1.3 have the same [dependencies](../../../lean/verification/dependencies.txt).
The [theorem table](../../../lean/verification/theorems.tsv) gives the complete list for each named theorem.

| Proved result | Assumptions |
| --- | --- |
| [The compact realization](../../../lean/Upq/FlagIntertwiners.lean#L138) and [elementary intertwining operators](../../../lean/Upq/FlagIntertwiners.lean#L159) | 2(a) |
| [Lowest compact types of irreducible quotients](../../../lean/Upq/ParabolicParameters.lean#L10) | 2(a), 2(b) |
| [The list criterion](../../../lean/Upq/ListCriterion.lean#L9) | 1, 2(a), 2(b) |
| [Existence of block parameters](../../../lean/Upq/Aq/ThetaClassification.lean#L58) | 3(a), 4(a), 6(a) |
| [Uniqueness in terms of the positive and residual multisets](../../../lean/Upq/Aq/RestoreLabels.lean#L30) | 4(b) |
| [Real induction with compact residual factor](../../../lean/Upq/Aq/MethodII.lean#L21) | 3(a), 3(b), 5, 6(a) |
| [Occurrence of the shifted compact type](../../../lean/Upq/Aq/ShiftedOccurrence.lean#L34) | None |
| [Induction from separated blocks](../../../lean/Upq/Aq/InductionByStages.lean#L18) and [the case of three factors](../../../lean/Upq/Aq/Recovery.lean#L29) | 3(a), 6(a), 6(b), 7(a) |
| [Convergence and the invariant pairing](../../../lean/Upq/OrdinaryOscillator.lean#L59) | 11 |

The [invariant theory of traces](../../../lean/Upq/TraceTheorem.lean) and
[contractions](../../../lean/Upq/VectorCovectors.lean) follows from
[Schur–Weyl duality](../../../lean/Upq/TensorCommutant.lean#L75). These arguments use no external assumptions.

## The converse in §19

Write $`K=U(p)\times U(q)`$. For a list of inducing parameters, (26) is the
implication from nonnegativity of the first compact tests to positivity on
the $`U(p)`$-invariants of the irreducible quotient. Its form before passage
to the radical quotient is [the list criterion](../../../lean/Upq/ListCriterion.lean#L9).

Section 19 explains that Theorem 1.1 in all ranks would imply (26).
Using that implication to supply (26) in §20 would be circular.
The actual [proof of (26)](../../../lean/Upq/ConcreteCriterion.lean#L22)
uses the argument by least length and [deletion of an extreme row](../../../lean/Upq/ExtremeTests.lean#L76).
It uses neither principal theorem.

For Theorem 1.1, the [reduction](../../../lean/Upq/Reduction.lean#L13)
transports a negative square together with the first tests. In compact
ranks it uses the [separate compact proof](../../../lean/Upq/Tangent.lean#L57).
The [compact realization](../../../lean/Upq/CompactTests.lean#L9) and (26)
then exclude that negative square in the [proof of Theorem 1.1](../../../lean/Upq/FromLists.lean#L12).

There is a difference from §§1.2 and 27 of the manuscript. The manuscript
avoids Theorem 18.1 in its proof of Theorem 1.3. In Lean,
[`all_smaller`](../../../lean/Upq/Aq/LeadingSign.lean#L15) applies the proved
list criterion to shorter lists. This gives [positivity after deletion](../../../lean/Upq/Aq/LeadingSign.lean#L18),
used in [Lemma 27.4](../../../lean/Upq/Aq/Separation.lean#L14) and the
[placement of a column](../../../lean/Upq/Aq/ByPolynomials.lean#L39).
Theorem 1.1 and the oscillator assumption are absent from this argument.

## The two directions of Theorem 1.3

Put $`N=p+q`$. Let $`\rho_N`$ denote the half-sum of the standard positive roots
of $`\mathfrak{gl}_N`$. Let $`X`$ be an irreducible Harish–Chandra module for
$`U(p,q)`$ with infinitesimal character in
$`\rho_N+\mathbb Z^N`$ up to permutation. A
[weakly fair character presentation](../../../lean/Upq/Aq/Induction.lean#L95)
is an isomorphism of $`X`$ with a nonzero weakly fair middle-degree
cohomological induction of a determinant character.

**From a presentation to unitarity.** Entry 8 is the classical implication
for a given unitary inducing line. [Knapp–Vogan, Theorems 0.53(b) and 0.54](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33)
identify the middle left and right inductions and give unitarity.
[`Presentation.unitary`](../../../lean/Upq/Aq/WeaklyFair.lean#L134) uses
entry 8 as its only project axiom.

**From unitarity to a presentation.** This is Vogan’s conjecture, stated in
[Trapa, Conjecture 1.1](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=1).
Three points in its proof distinguish the hypotheses from the conclusion.

1. [Trapa, Theorem 3.1(b)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5)
   starts with a specified character in the mediocre range.
   [Entry 9](../../../lean/Upq/Aq/Transitivity.lean#L40) gives concentration
   and irreducibility when the induction is nonzero.
   For a refinement by determinant characters, [induction in stages](../../../lean/Upq/Aq/Transitivity.lean#L53)
   follows from [normalized coinduction](../../../lean/Upq/Aq/NormalizedStages.lean#L74)
   and [composition in the unique surviving degree](../../../lean/Upq/Aq/ConcentratedStages.lean#L26).
   Even when entry 8
   occurs within the forward argument, [the module in question](../../../lean/Upq/Aq/ReturnColumn.lean#L227)
   already comes with inducing data. The [reordering argument](../../../lean/Upq/Aq/Slide.lean#L161)
   first gives a weakly fair presentation for that module.
2. [Wong–Zhang, §§2.1–2.3](https://arxiv.org/html/2401.15660v3) concern
   general $`U(p,q)`$. The [induced series in the conclusion of 4(a)](../../../lean/vendor/FPP/AlgebraicFPP/Symplectic/UnitaryInducingOrientations.lean#L48)
   requires a [subquotient of induction from a block principal series](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L235).
   The conclusion of Theorem 1.3 requires an isomorphism with induction
   from a one-dimensional character in the weakly fair range.
   Wong–Zhang’s Theorem 5.2 concerns $`U(n,2)`$ and is not used.
3. The [restricted assertion for nonzero upper invariants](../../../lean/Upq/Aq/Reduction.lean#L14)
   is a premise of a reduction. It is [deduced from the list construction](../../../lean/Upq/Aq/ScalarPlan.lean#L91).
   The proof then uses [enlargement and retraction](../../../lean/Upq/Aq/Reduction.lean#L24)
   and [cancellation of common exterior parameters](../../../lean/Upq/Aq/Recovery.lean#L74).
   The compact case has its [own construction](../../../lean/Upq/Aq/CompactBorel.lean).

## Use of the external theorems

**Theorem 1.1.** The [reduction](../../../lean/Upq/Reduction.lean#L13) transfers a negative square together with the first compact tests.
At this stage the source is Hermitian and its unitarity is still at issue.
Entry 11 supplies the measure, globalization, polynomial actions and infinitesimal-character correspondence.
Lean proves [convergence for large rank](../../../lean/Upq/OscillatorStage.lean#L60),
[convergence of the rescaled forms](../../../lean/Upq/OscillatorLimit.lean#L57)
and [transfer of signs](../../../lean/Upq/StableSigns.lean#L28).

**Passage to the principal series.** The existence theorem gives the block parameters.
The [compact cochain argument](../../../lean/Upq/Aq/BlockOrder.lean) gives
[partial-sum inequalities](../../../lean/Upq/Parabolic.lean#L22).
For a [bounded lowest type](../../../lean/Upq/Aq/BoundedLowest.lean#L31),
the [calculation of the contents](../../../lean/Upq/Aq/BalancedContents.lean) gives
the hypotheses of [real induction](../../../lean/Upq/Aq/MethodII.lean#L49).
[Multiplicity one](../../../lean/Upq/Aq/GeneratedQuotient.lean#L192) and the quotient theorem in entry 2 turn the resulting subquotient into a
[quotient](../../../lean/Upq/Aq/LargeFlag.lean#L35).
This proves the [principal-series assertion](../../../lean/Upq/PrincipalSeries.lean#L26).

**Comparison of standard modules.** Entry 3 compares composition factors with multiplicities.
It suffices for [changing the chamber](../../../lean/Upq/Aq/ChangeChamber.lean#L59) after the compact-type calculation and the Euler characteristic argument.
Entry 5 identifies the entire standard module with a real principal series, and entry 6(b) identifies the entire standard module obtained by induction in stages.
Both isomorphisms are external. The [comparison on a common Levi](Justification.md#real-induction-from-the-block-parameters)
and the [tensor product over the Levi factors](Justification.md#finite-length-and-induction-in-stages)
describe what must be checked in applying the classical theorems.


**The two forms of the Blattner formula.** Both use [Vogan, Theorem 6.3.12](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190).
Entry 10(a) permits an infinite-dimensional coefficient on one Levi block and
assumes concentration. Entry 10(b) permits arbitrary finite-dimensional coefficients
in every range. The [Cauchy identity](../../../lean/Upq/Aq/RectangularCauchy.lean),
[compact alternation](../../../lean/Upq/Aq/Blattner.lean) and
[stable multiplicities](../../../lean/Upq/Aq/StableMultiplicity.lean) are deductions.

## The shift in entry 6

Let $`\mathfrak q=\mathfrak l+\mathfrak u`$ be the parabolic for the individual
blocks in decreasing order of content. Let
$`\mathfrak q'=\mathfrak l'+\mathfrak u'`$ be the larger parabolic obtained by
grouping consecutive blocks. For a nilradical $`\mathfrak v`$, write
$`\rho(\mathfrak v)`$ for half the sum of its roots.
The compact parameter $`\lambda_a`$ is constant on each individual block.

**Lemma.** The compact parameter on the grouped Levi subgroup is
$`\lambda_a-\rho(\mathfrak u')`$.
For group sizes $`m,N,m`$, where $`N=p+q`$, the constants added to the doubled
contents to recover the ambient parameter are

```math
N+m,\qquad 0,\qquad -(N+m).
```

**Proof.** Since $`\mathfrak u=\mathfrak u'\oplus(\mathfrak u\cap\mathfrak l')`$,
the two shifts satisfy

```math
\rho(\mathfrak u)=\rho(\mathfrak u')+\rho(\mathfrak u\cap\mathfrak l').
```

Within the grouped Levi one adds only the second summand to the initial compact differential.
The change from the ambient parameter to the grouped parameter is therefore
$`-\rho(\mathfrak u')`$. Each coordinate contributes once for every later coordinate
outside its group and with sign $`-1`$ for every earlier coordinate outside its group.
This gives the displayed values of $`2\rho(\mathfrak u')`$. See the
[root count](../../../lean/Upq/Aq/WeaklyFair.lean#L42) and the
[identity for nested parabolics](../../../lean/Upq/Aq/NestedData.lean#L45). $`\square`$

**Remark.** The difference $`\rho(\mathfrak u)-\rho(\mathfrak u')`$ printed after (7) in
[Wong–Zhang, §2.3](https://arxiv.org/pdf/2401.15660v3#page=8)
is the shift for induction *within* the grouped Levi subgroup.
For four singleton blocks grouped into sizes $`1,2,1`$, one obtains

```math
2\rho(\mathfrak u)=(3,1,-1,-3),\qquad
2\rho(\mathfrak u')=(3,0,0,-3).
```

Their difference is nonconstant on the middle group. The
[recovery of the ambient parameter](../../../lean/Upq/Aq/RestoreLabels.lean#L117)
uses the three constants of the lemma.

The [proof for separated blocks](Justification.md#induction-of-the-designated-constituents)
identifies the constituent, including all exponents and orientations.
The [extension of the labels](../../../lean/Upq/Aq/Recovery.lean#L59) then uses irreducibility.
Theorem 1.3 uses entry 6(b) here. Theorem 1.1 is independent of it.

## The two induction formulas

For cohomological induction, [finite length](../../../lean/Upq/Aq/EulerFinite.lean) and
[the expansion in regular Weyl numerators](../../../lean/Upq/Aq/EulerOperation.lean)
use entries 3(a), 4(a) and 6(a). The [identification of simple Levi modules](../../../lean/Upq/Aq/LeviCoefficient.lean)
and [compact conjugacy](../../../lean/Upq/Aq/InductionConjugacy.lean) require no project axioms.
The [long exact sequence](../../../lean/Upq/Aq/DerivedClasses.lean),
[filtration](../../../lean/Upq/Aq/ParabolicFiltration.lean) and
[derived projection formula](../../../lean/vendor/FPP/ClassicalFPP/ZuckermanTensorProjection.lean#L93)
give the [tensor identity](../../../lean/Upq/Aq/LeviTensor.lean#L323).
Entry 10(b) gives the [compact multiplicities](../../../lean/Upq/Aq/BlattnerFormula.lean).
The [Weyl character formula](../../../lean/Upq/Aq/WeylCharacter.lean) and
[stabilization](../../../lean/Upq/Aq/RootPartition.lean) are proved independently.

For real parabolic induction, the [construction](../../../lean/Upq/Aq/RealGrowth.lean)
starts with the common compact realization in entry 2(a). Lean proves
[finite length](../../../lean/Upq/Aq/MetricOrthogonal.lean), the
[tensor formula](../../../lean/Upq/Aq/RealTensor.lean) and
[infinitesimal character](../../../lean/Upq/Aq/RealSpectrum.lean). The
[comparison](../../../lean/Upq/Aq/CompactTests.lean) uses the same
[exterior operations](../../../lean/Upq/Aq/ExteriorOperation.lean) on both sides.
