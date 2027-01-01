# Logical dependence of the principal results

Theorems 1.1 and 1.3 both use Theorem 18.1 for lists. Neither uses the other.
Corollary 1.4 combines the two equivalences.

## Which assumptions are used

The numbers below refer to the [catalogue of assumptions](admissions.md).
They include hypotheses used through intermediate theorems.

| Scope | Entries | Mathematical content |
| --- | --- | --- |
| Both theorems | 1, 3, 4, 8(a), 9 | The algebraic pair, compact picture, generation by lowest types, existence of block parameters and real induction |
| Theorem 1.1 only | 2 | Oscillator representations and the invariant integral |
| Theorem 1.3 only | 5–7, 8(b), 10–12 | Cohomological induction, uniqueness and recovery of block parameters and Euler multiplicities |

All eight formulations of Theorem 1.3 have the same [dependencies](../../../lean/verification/dependencies.txt).
The [list criterion](../../../lean/Upq/ListCriterion.lean#L9) uses entries 1, 3 and 4.
The [invariant theory of traces](../../../lean/Upq/TraceTheorem.lean) and
[contractions](../../../lean/Upq/VectorCovectors.lean) both follow from
[Schur–Weyl duality](../../../lean/Upq/TensorCommutant.lean#L75), proved in Lean.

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

**From a presentation to unitarity.** Entry 5 is the classical implication
for a given unitary inducing line. [Knapp–Vogan, Theorems 0.53(b) and 0.54](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33)
identify the middle left and right inductions and give unitarity.
[`Presentation.unitary`](../../../lean/Upq/Aq/WeaklyFair.lean#L134) uses
entry 5 as its only project axiom.

**From unitarity to a presentation.** This is Vogan’s conjecture, stated in
[Trapa, Conjecture 1.1](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=1).
The following three steps establish the implication.

1. [Trapa, Theorem 3.1(b)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5)
   starts with a specified character in the mediocre range.
   [Entry 6](../../../lean/Upq/Aq/Transitivity.lean#L40) gives concentration
   and irreducibility when the induction is nonzero.
   For a refinement by determinant characters, [induction in stages](../../../lean/Upq/Aq/Transitivity.lean#L53)
   follows from [normalized coinduction](../../../lean/Upq/Aq/NormalizedStages.lean#L74)
   and [composition in the unique surviving degree](../../../lean/Upq/Aq/ConcentratedStages.lean#L26).
   Even when entry 5
   occurs within the forward argument, [the module in question](../../../lean/Upq/Aq/ReturnColumn.lean#L227)
   already comes with inducing data. The [reordering argument](../../../lean/Upq/Aq/Slide.lean#L161)
   first gives a weakly fair presentation for that module.
2. [Wong–Zhang, §§2.1–2.3](https://arxiv.org/html/2401.15660v3) concern
   general $`U(p,q)`$. The [induced series in entry 8](../../../lean/vendor/FPP/AlgebraicFPP/Symplectic/UnitaryInducingOrientations.lean#L48)
   requires a [subquotient of induction from a block principal series](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L235).
   The conclusion of Theorem 1.3 requires an isomorphism with induction
   from a one-dimensional character in the weakly fair range.
   Wong–Zhang’s Theorem 5.2 concerns $`U(n,2)`$ and is not used.
3. The [restricted assertion for nonzero upper invariants](../../../lean/Upq/Aq/Reduction.lean#L14)
   is a premise of a reduction. It is [deduced from the list construction](../../../lean/Upq/Aq/ScalarPlan.lean#L91).
   The proof then uses [enlargement and retraction](../../../lean/Upq/Aq/Reduction.lean#L24)
   and [cancellation of common exterior parameters](../../../lean/Upq/Aq/Recovery.lean#L52).
   The compact case has its [own construction](../../../lean/Upq/Aq/CompactBorel.lean).

## Assumptions requiring particular care

**Entry 2.** The [reduction for Theorem 1.1](../../../lean/Upq/Reduction.lean#L13)
must transfer a negative square together with the first compact tests.
At this point the source is Hermitian and its unitarity is still at issue.
[Loke–Ma, Proposition 2.1](https://arxiv.org/pdf/1302.1031#page=7) applies
to the compact spectrum. Their unitarity argument in §2.2 would require
unitarity of the source. The [five clauses of entry 2](admissions.md#ordinary-theta-correspondence)
give a single family in which Lean proves [convergence of the rescaled forms](../../../lean/Upq/OscillatorLimit.lean#L57)
and [transfer of signs](../../../lean/Upq/StableSigns.lean#L28). Theorem 1.3 is independent
of this assumption.

**Entries 3, 4, 8 and 9.** Entry 8 gives the inducing data for an
irreducible module. The [compact cochain argument](../../../lean/Upq/Aq/BlockOrder.lean)
then gives [the partial-sum inequalities](../../../lean/Upq/Parabolic.lean#L22).
For the [bounded lowest type](../../../lean/Upq/Aq/BoundedLowest.lean#L31), the
[block calculation](../../../lean/Upq/Aq/BalancedContents.lean) supplies the hypotheses
of entry 9. The occurrence as a subquotient becomes a
[quotient](../../../lean/Upq/Aq/LargeFlag.lean#L48) by multiplicity one and entry 4.
This proves the [principal-series assertion](../../../lean/Upq/PrincipalSeries.lean#L26).
Entry 3 provides the elementary intertwiners.
[Knapp–Stein, Proposition 7.1(i)](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=30)
concerns unnormalized intertwiners. Proposition 8.5(v) concerns normalized
operators at imaginary parameters and cannot justify the real specialization.
The [homogeneous coefficient identities](../../../lean/Upq/PlaneCoefficients.lean#L9)
follow from [regular radial integrals and a common limiting scalar](../../../lean/Upq/FlagIntertwiners.lean#L62).
[Interchanging consecutive inducing factors](../../../lean/Upq/AdjacentFlags.lean#L64) uses the same compact picture. The [normalization](../../../lean/Upq/PlaneCoefficients.lean#L24)
and [comparison of forms on the quotient](../../../lean/Upq/OppositionForm.lean)
are proved separately.

**Entries 11 and 12.** Both use [Vogan, Theorem 6.3.12](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190).
Entry 11 permits an infinite-dimensional coefficient on one Levi block and
assumes concentration. Entry 12 permits arbitrary finite-dimensional coefficients
in every range. The [Cauchy identity](../../../lean/Upq/Aq/RectangularCauchy.lean),
[compact alternation](../../../lean/Upq/Aq/Blattner.lean) and
[stable multiplicities](../../../lean/Upq/Aq/StableMultiplicity.lean) are deductions.

## The shift in entry 10

Let $`\mathfrak q=\mathfrak l+\mathfrak u`$ be the parabolic for the individual
blocks in decreasing order of content. Let
$`\mathfrak q'=\mathfrak l'+\mathfrak u'`$ be the larger parabolic obtained by
grouping consecutive blocks. For a nilradical $`\mathfrak v`$, write
$`\rho(\mathfrak v)`$ for half the sum of its roots.
The compact parameter $`\lambda_a`$ is constant on each individual block.
Making it constant on each group of blocks while preserving the strict order
between groups is a singularization in the sense of
[Salamanca-Riba–Vogan, (2.3a)](https://math.mit.edu/~dav/unitAMrev.pdf#page=17).

**Lemma.** The parameter on the grouped Levi in
[Theorem 2.13(b)](https://math.mit.edu/~dav/unitAMrev.pdf#page=18) is
$`\lambda_a-\rho(\mathfrak u')`$. For group sizes $`m,N,m`$ with
$`N=p+q`$, the three constants to add to the doubled Levi contents
to recover the ambient contents in doubled coordinates are

$$
N+m,\qquad 0,\qquad -(N+m).
$$

**Proof.** Theorem 2.13(b) uses the nilradical of the parabolic defined
by the singularized parameter. This is $`\mathfrak u'`$. Each coordinate
in a group contributes once for every later coordinate outside its group
and with sign $`-1`$ for every earlier coordinate outside its group.
Consequently $`2\rho(\mathfrak u')`$ has the stated values.
This is the [root count](../../../lean/Upq/Aq/WeaklyFair.lean#L42)
for the [three groups](../../../lean/Upq/Aq/Extension.lean#L15)
used in [entry 10](../../../lean/Upq/Aq/Recovery.lean#L25). $`\square`$

**Remark.** The sentence after (7) in [Wong–Zhang, §2.3](https://arxiv.org/pdf/2401.15660v3#page=8)
uses $`\rho(\mathfrak u)-\rho(\mathfrak u')`$. By (2.3f) of
Salamanca-Riba–Vogan this is $`\rho(\mathfrak u\cap\mathfrak l')`$,
the shift for induction *within* the grouped Levi. For four singleton
blocks grouped into sizes $`1,2,1`$ one obtains

$$
2\rho(\mathfrak u)=(3,1,-1,-3),\qquad
2\rho(\mathfrak u')=(3,0,0,-3).
$$

Their difference is nonconstant on the middle group. The distinction
affects the citation. The [restoration in Lean](../../../lean/Upq/Aq/RestoreLabels.lean#L131)
uses the three constants of the lemma.

**Scope.** Theorem 2.13(b) identifies a distinguished subquotient in
the left induction by its lowest compact types. Entry 10 also identifies
its full parameter in the right induction used here. This includes the
continuous parameters and the orientations of the residual tempered
blocks. The identification remains an assumption in Lean.
[Lemma 11](Justification.md#restoring-the-three-parts) gives the mathematical deduction
using exactness in the outer good range and the induction-in-stages
spectral sequence for the full principal series. Its only direct
application is [extension of the labels](../../../lean/Upq/Aq/Recovery.lean#L37)
in the proof of Theorem 1.3. Theorem 1.1 is independent of entry 10.

## The two induction formulas

For cohomological induction, [finite length](../../../lean/Upq/Aq/EulerFinite.lean) and
[the expansion in regular Weyl numerators](../../../lean/Upq/Aq/EulerOperation.lean)
use only entry 8. The [identification of simple Levi modules](../../../lean/Upq/Aq/LeviCoefficient.lean)
and [compact conjugacy](../../../lean/Upq/Aq/InductionConjugacy.lean) require no project axioms.
The [long exact sequence](../../../lean/Upq/Aq/DerivedClasses.lean),
[filtration](../../../lean/Upq/Aq/ParabolicFiltration.lean) and
[derived projection formula](../../../lean/vendor/FPP/ClassicalFPP/ZuckermanTensorProjection.lean#L93)
give the [tensor identity](../../../lean/Upq/Aq/LeviTensor.lean#L367).
Entry 12 gives the [compact multiplicities](../../../lean/Upq/Aq/BlattnerFormula.lean).
The [Weyl character formula](../../../lean/Upq/Aq/WeylCharacter.lean) and
[stabilization](../../../lean/Upq/Aq/RootPartition.lean) are proved independently.

For real parabolic induction, the [construction](../../../lean/Upq/Aq/RealGrowth.lean)
starts with the common compact realization in entry 3. Lean proves
[finite length](../../../lean/Upq/Aq/MetricOrthogonal.lean), the
[tensor formula](../../../lean/Upq/Aq/RealTensor.lean) and
[infinitesimal character](../../../lean/Upq/Aq/RealSpectrum.lean). The
[comparison](../../../lean/Upq/Aq/CompactTests.lean) uses the same
[exterior operations](../../../lean/Upq/Aq/ExteriorOperation.lean) on both sides.
