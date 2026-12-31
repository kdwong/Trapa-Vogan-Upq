# Logical dependence of the principal results

The manuscript *First Signatures and Unitarity for U(p,q)* (14 December 2026)
is the text being formalized. The [catalogue](admissions.md) uses its section
numbers to locate arguments. The external bibliography lists other works.
In particular, [Trapa’s 2001 paper](https://www.math.utah.edu/~ptrapa/newestaql.pdf)
and [Knapp–Vogan’s 1995 book](https://www.math.stonybrook.edu/~aknapp/books/kv.html)
are distinct from the manuscript.

**Conclusion.** Neither principal theorem is used to prove the other.
Both use the independently proved list assertion of Theorem 18.1.
No circular use of a principal conclusion was found in the 22 assumptions.
The results remain conditional on those assumptions, including the
specializations distinguished in the catalogue.

## Which assumptions are used

The numbers below refer to the [catalogue of assumptions](admissions.md).
They include hypotheses used through intermediate theorems.

| Scope | Entries | Mathematical content |
| --- | --- | --- |
| Both theorems | 1, 3, 5, 7, 9, 10 | The standard pair, contractions of vectors and covectors, flag existence, tempered blocks, survival in quotients and the compact picture |
| Theorem 1.1 only | 2, 4, 6, 8 | Traces of cycles, the oscillator representation, support of a compact type and continuous parameters |
| Theorem 1.3 only | 11–22 | Cohomological induction, block parameters, Euler characters and tensor identities |

All eight formulations of Theorem 1.3 have the same dependencies. Corollary 1.4 uses the union.
The [highest weight results](Justification.md#compact-representation-theorems) and the
[compact multiplicity formula](../../../lean/Upq/CompactReciprocity.lean#L63) use no project axioms.

| Result | Earlier results used | Project axioms, counted transitively |
| --- | --- | ---: |
| [Theorem 18.1 for lists](../../../lean/Upq/ListCriterion.lean#L9) | [Compact criterion](../../../lean/Upq/ConcreteCriterion.lean#L22) and [deletion](../../../lean/Upq/ExtremeTests.lean#L76) | 6 |
| [Theorem 1.1](../../../lean/Upq/Main.lean#L19) | Theorem 18.1 and the reduction to upper invariants | 10 |
| [Theorem 1.3](../../../lean/Upq/Aq/Main.lean#L54) | Theorem 18.1 in the separation argument, character induction and the rank reduction | 18 |
| [Corollary 1.4](../../../lean/Upq.lean#L24) | Theorems 1.1 and 1.3 | 22 |

The counts include declarations used in types, definitions and proofs.
The [axiom report](../../../lean/verification/dependencies.txt) and
[theorem dependencies](../../../lean/verification/theorems.tsv)
record the assumptions. The relations between the theorems were checked
separately by following references in their types and proof terms, including
auxiliary declarations. A reference to the **statement** of a theorem as
the conclusion of a reduction must be distinguished from invoking its proof.

## The converse in §19

Write $`K=U(p)\times U(q)`$. For a list of inducing parameters, (26) is the
implication from nonnegativity of the first compact tests to positivity on
the $`U(p)`$-invariants of the irreducible quotient. Its form before passage
to the radical quotient is [the list criterion](../../../lean/Upq/ListCriterion.lean#L9).

Section 19 explains that Theorem 1.1 in all ranks would imply (26).
Using that implication to supply (26) in §20 would be circular.
The actual [proof of (26)](../../../lean/Upq/ConcreteCriterion.lean#L22)
uses the argument by least length and [deletion of an extreme row](../../../lean/Upq/ExtremeTests.lean#L76).
It uses neither principal theorem. Its project axioms are precisely
entries 1, 3, 5, 7, 9 and 10.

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

**From a presentation to unitarity.** Entry 11 is the classical implication
for a given unitary inducing line. [Knapp–Vogan, Theorems 0.53(b) and 0.54](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33)
identify the middle left and right inductions and give unitarity.
[`Presentation.unitary`](../../../lean/Upq/Aq/WeaklyFair.lean#L134) uses
entry 11 as its only project axiom.

**From unitarity to a presentation.** This is Vogan’s conjecture, stated in
[Trapa, Conjecture 1.1](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=1).
The conjecture is not assumed. Three distinctions matter.

1. [Trapa, Theorem 3.1(b)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5)
   starts with a specified character in the mediocre range.
   [Entry 12](../../../lean/Upq/Aq/Transitivity.lean#L89) gives concentration
   and irreducibility when the induction is nonzero. Even when entry 11
   occurs within the forward argument, [the module in question](../../../lean/Upq/Aq/ReturnColumn.lean#L227)
   already comes with inducing data. The [reordering argument](../../../lean/Upq/Aq/Slide.lean#L161)
   first gives a weakly fair presentation for that module.
2. [Wong–Zhang, §§2.1–2.3](https://arxiv.org/html/2401.15660v2) concern
   general $`U(p,q)`$. The [induced series in entry 15](../../../lean/vendor/FPP/AlgebraicFPP/Symplectic/UnitaryInducingOrientations.lean#L48)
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

**Entry 4.** [Loke–Ma, Proposition 2.1](https://arxiv.org/pdf/1302.1031#page=7)
allows an irreducible genuine module on the smaller side. The subsequent
unitarity argument in §2.2 assumes a unitarizable source and cannot be used
to prove the assertion for an arbitrary Hermitian source. Entry 4 assumes
the [harmonic evaluation map](../../../lean/Upq/SeeSaw.lean#L25),
the integral on algebraic tensors and the orthogonal sum rule in compatible
realizations. Lean [descends the pairing](../../../lean/Upq/OscillatorResults.lean#L170)
and [constructs a common finite measure](../../../lean/Upq/OscillatorResults.lean#L14).
It deduces [convergence of the rescaled forms](../../../lean/Upq/OscillatorLimit.lean#L57)
and [the required signs](../../../lean/Upq/StableSigns.lean#L28).
[Lemmas 3–5](Justification.md#oscillator-representations) give a common realization and the convergence proof for Hermitian sources.
The full index equality of Proposition 3.1 is unnecessary for this deduction.

**Entries 6 and 8–10.** The [support assumption](../../../lean/Upq/Parabolic.lean#L129)
precedes the [partial-sum inequalities](../../../lean/Upq/Parabolic.lean#L143).
The flag assumptions supply the constituent and individual operators.
[Knapp–Stein, Proposition 7.1(i)](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=30)
concerns unnormalized intertwiners. Proposition 8.5(v) concerns normalized
operators at imaginary parameters and cannot justify the real specialization.
The [homogeneous coefficient identities](../../../lean/Upq/PlaneCoefficients.lean#L9)
follow from [regular radial integrals and a common limiting scalar](../../../lean/Upq/FlagIntertwiners.lean#L70).
[Adjacent flags](../../../lean/Upq/AdjacentFlags.lean#L77) are handled in that
same compact picture. The [normalization](../../../lean/Upq/PlaneCoefficients.lean#L24)
and [comparison of forms on the quotient](../../../lean/Upq/OppositionForm.lean)
are proved separately.

**Entry 19.** [Wong–Zhang, equation (24)](https://arxiv.org/html/2401.15660v2)
concerns a character and concentration in one degree.
[Vogan, Theorem 6.3.12, pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190)
gives an equality for a finite-length inducing module. The [general compact Cauchy expansion](../../../lean/Upq/Aq/CompactEuler.lean#L437)
remains an input. The [finiteness of its coefficient sum](../../../lean/Upq/Aq/CompactEuler.lean#L340) is proved, as is its [two-rectangle specialization](../../../lean/Upq/Aq/CompactEuler.lean#L450). The [alternation (115)](../../../lean/Upq/Aq/Blattner.lean#L179)
and [the resulting multiplicities](../../../lean/Upq/Aq/StableMultiplicity.lean#L141)
are deductions.

## The shift in entry 18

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
used in [entry 18](../../../lean/Upq/Aq/Recovery.lean#L25). $`\square`$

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
the left induction by its lowest compact types. Entry 18 also identifies
its full parameter in the right induction used here. This includes the
continuous parameters and the orientations of the residual tempered
blocks. The identification remains an assumption in Lean.
[Lemma 11](Justification.md#the-block-labels) gives the mathematical deduction
using exactness in the outer good range and the induction-in-stages
spectral sequence for the full principal series. Its only direct
application is [extension of the labels](../../../lean/Upq/Aq/Recovery.lean#L37)
in the proof of Theorem 1.3. Theorem 1.1 is independent of entry 18.

## The two induction formulas

[Entry 20](../../../lean/Upq/Aq/LeviTensor.lean#L478) supplies the
cohomological Euler operation and the exterior tensor action on composition
series. [Entry 21](../../../lean/Upq/Aq/CompactTests.lean#L118) uses that Euler
operation in the compact character formula. The real induction assumption in entry 22 is
quantified over the exterior action. Lean specializes it to the action chosen
in entry 20. Neither statement uses the signed matching formula or the
existence of a character presentation.

The following elementary argument explains the tensor step of §22.2.
It concerns only one ingredient of these assumptions.

**Lemma.** Let $`R:\mathcal C\to\mathcal D`$ be a restriction functor with
right adjoint $`I`$. Let $`F\in\mathcal C`$ be a finite-dimensional representation with
dual $`F^*`$. Suppose that both categories of representations are closed under
these tensor operations, that tensoring by the dual is left adjoint to
tensoring by the representation, and that restriction commutes with both
operations.
Then for every $`B\in\mathcal D`$ there is a natural isomorphism

$$
I(B)\otimes F \simeq I(B\otimes R(F)).
$$

**Proof.** For every $`A\in\mathcal C`$, tensor duality and adjunction give

$$
\begin{aligned}
\mathrm{Hom}_{\mathcal C}(A,I(B)\otimes F)
&\simeq \mathrm{Hom}_{\mathcal C}(A\otimes F^*,I(B))\\
&\simeq \mathrm{Hom}_{\mathcal D}(R(A)\otimes R(F)^*,B)\\
&\simeq \mathrm{Hom}_{\mathcal D}(R(A),B\otimes R(F))\\
&\simeq \mathrm{Hom}_{\mathcal C}(A,I(B\otimes R(F))).
\end{aligned}
$$

The isomorphisms are natural in $`A`$ and $`B`$. The assertion follows
from the Yoneda lemma. $`\square`$

For the right derived version, assume in addition that the categories are
abelian with enough injectives and that tensoring with the indicated
representations and their duals is exact. Tensoring preserves injectives
because it has an exact left adjoint, tensoring with the dual. Applying the
lemma to an injective resolution and taking cohomology therefore gives the
same identity in each degree.

The [derived Zuckerman projection theorem](../../../lean/vendor/FPP/ClassicalFPP/ZuckermanTensorProjection.lean#L93)
is applied [in each degree](../../../lean/Upq/Aq/LeviTensor.lean#L229).
The remaining [filtration assertion](../../../lean/Upq/Aq/LeviTensor.lean#L352)
concerns the normalized coinduced module tensored with the finite coefficient
restricted to the smaller compact group. [Alternation](../../../lean/Upq/Aq/LeviTensor.lean#L43)
gives the exterior expansion and [a transposition](../../../lean/Upq/Aq/LeviTensor.lean#L70)
cancels every repeated entry in a single block. The very same calculation
applies to the [residual compact coordinates of real induction](../../../lean/Upq/Aq/RealEuler.lean#L72).

The [stabilized finite coefficient formula](../../../lean/Upq/Aq/EulerTrace.lean#L642)
assumes a finite character identity for all sufficiently large cutoffs.
[Finite coefficient extraction](../../../lean/Upq/Aq/EulerTrace.lean#L620),
[passage to the limit](../../../lean/Upq/Aq/EulerTrace.lean#L574) and
[summation](../../../lean/Upq/Aq/EulerTrace.lean#L631) give the prescribed
integrand. [Translation](../../../lean/Upq/Aq/Translation.lean#L239),
[the signed matching identity up to a common nonzero factor](../../../lean/Upq/Aq/CompactFormula.lean#L180)
and the [criterion for the designated constituent](../../../lean/Upq/Aq/CharacterCriterion.lean#L241)
are deductions.
