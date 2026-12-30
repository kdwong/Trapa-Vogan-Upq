# Admitted results

The entries below are the **38 project axioms used by the principal results**.
Each entry identifies the precise Lean declaration, states the assertion
assumed there, and gives the corresponding theorem, formula, or section
of the cited source. A citation identifies the mathematical input.
When a declaration combines published results with identifications specific
to this formalization, the entry also states which identifications are
included in the assumption.

| Result | Project axioms used |
| --- | ---: |
| [Theorem 1.1](../../../lean/Upq/Main.lean) | 27 |
| [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), each of its eight forms | 31 |
| [Corollary 1.4](../../../lean/Upq.lean) | 38 |

Theorems 1.1 and 1.3 have 20 axioms in common. The corollary uses their union.
The standard logical axioms `propext`, `Classical.choice`, and
`Quot.sound` are outside these counts. The [Lean dependency report](../../../lean/verification/dependencies.txt)
and the [per-declaration comparison](../../../lean/verification/assumptions.tsv)
give the transitive dependencies. The theorem-specific notes give further
scope details for [Theorem 1.1](Assumptions.md) and
[Theorem 1.3 and Corollary 1.4](CharacterInduction.md).

## Contents

- [Compact groups and highest weights](#compact-groups-and-highest-weights)
- [Invariant theory](#invariant-theory)
- [Ordinary theta correspondence](#ordinary-theta-correspondence)
- [Normalized real parabolic induction](#normalized-real-parabolic-induction)
- [Cohomological ranges and induction in stages](#cohomological-ranges-and-induction-in-stages)
- [Langlands parameters and block recovery](#langlands-parameters-and-block-recovery)
- [Euler classes and tensor identities](#euler-classes-and-tensor-identities)
- [Bibliography](#bibliography)

## Compact groups and highest weights

### 1. The algebraic pair for $`U(p,q)`$

The standard algebraic pair exists in every rank with the matrix realization, the
complexification of the compact group, and the compact types specified in `UnitaryPair`. The
coordinate-ring and compact-type identifications are included in the assumption.

**Lean declaration.** [`Upq.External.standardPair`](../../../lean/Upq/StandardPair.lean#L9).

**Reference.** [the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §1 and §1.3, for
the pair and its compact weights. [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), §2.1 and
Theorem 2.3(a)–(b), for the compact labels. The compatibility of these identifications with the
Lean presentation of the ABPTV pair is part of the admitted construction.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 2. Existence of a compact type

Each dominant integral weight of $`U(n)`$ is realized by a simple compact module with that
highest weight.

**Lean declaration.** [`Upq.Angular.Space.External.simple`](../../../lean/Upq/CompactHighest.lean#L20).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 25.17 and §27.3, applied to the integral weights of $`\mathrm{GL}_n`$.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 3. Dimension of the highest weight space

The highest weight space of the indicated simple compact type is one-dimensional.

**Lean declaration.** [`Upq.Angular.Space.External.highestLine`](../../../lean/Upq/OppositionForm.lean#L17).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Corollary 25.9 on the highest line in a Verma module, §25.2 on its irreducible quotient, and
Theorem 25.17.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 4. Isometric inclusion of a highest weight type

A nonzero highest vector in a rational compact module lies in an isometric equivariant copy of
its simple highest weight type.

**Lean declaration.** [`Upq.Angular.Space.External.highestCopy`](../../../lean/Upq/CompactHighest.lean#L25).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
§§25.1–25.3, complete reducibility, Schur's lemma and the highest weight classification. The
isometric normalization of the inclusion uses the invariant positive form.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 5. Orthogonal decomposition of a compact module

A rational finite-dimensional compact module splits as an orthogonal sum of simple highest
weight modules.

**Lean declaration.** [`Upq.Angular.Space.External.complete`](../../../lean/Upq/OrthogonalTypes.lean#L17).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
§25.1 and Theorem 25.17. The adjoint relations in the Lean hypotheses make the orthogonal
complement of a stable subspace stable.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 6. Dominance of all weights of a simple module

For the ordinary decreasing order, every weight has each initial partial sum at most the
corresponding partial sum of the highest weight.

**Lean declaration.** [`Upq.Angular.Space.External.dominance`](../../../lean/Upq/CompactPieri.lean#L40).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
§§25.2–25.3. The weights of a highest weight module lie below the highest weight by sums of
positive roots. The partial-sum version is the specialization to type A.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 7. One-box rules for the defining module and its dual

Tensoring a simple compact type by the defining representation or its dual gives the dominant
single-coordinate additions or subtractions with multiplicity one and the stated orthogonal
decomposition.

**Lean declaration.** [`Upq.Angular.Space.External.pieri`](../../../lean/Upq/CompactPieri.lean#L34).

**Reference.** [Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), Chapter
I, §5, (5.16)–(5.17). A determinant shift accommodates arbitrary integral weights, and
dualizing gives the subtraction rule.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 8. Unitary implementation of a permutation of coordinates

For a rational compact differential, a permutation of the diagonal coordinates and matrix units
is implemented by an isometry of the compact module.

**Lean declaration.** [`Upq.Angular.Space.External.permutation`](../../../lean/Upq/PermuteTypes.lean#L17).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 9.12 on integration of Lie algebra representations and §43 on compact groups and
descent through the central kernel. With integral torus weights the action descends to
$`U(n)`$. The isometry is the action of the permutation matrix.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 9. Highest weight spaces for the compact differential

For the compact differential of a Harish–Chandra module, the rationality conditions hold and
the resulting isotypic spaces and highest weight multiplicities agree with the compact coaction
multiplicities.

**Lean declaration.** [`Upq.External.hcDifferential`](../../../lean/Upq/CompactTheory.lean#L88).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
§§25.1–25.3 and §27.3. The comparison uses the restriction of rational
$`\mathrm{GL}_p\times\mathrm{GL}_q`$-representations to the compact real form. Its
identification with both Lean multiplicity definitions is included in the assumption.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 10. Isotypic projections in locally finite compact modules

A locally finite rational compact module admits canonical projections to its isotypic
components. The projections respect stable subspaces, have finite support on each vector, and
give the asserted highest-vector property on each isotypic component.

**Lean declaration.** [`Upq.External.compactResolution`](../../../lean/Upq/CompactTheory.lean#L110).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
§§25.1–25.3, applied to finite-dimensional invariant subspaces. Passing to the locally finite
module and constructing the compatible family of projections are part of the admitted
statement.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 11. One-box multiplicities for the product compact group

For an isotypic subspace and either the defining representation or its dual, the highest weight
spaces satisfy the single-box rule in the indicated row.

**Lean declaration.** [`Upq.External.compactPieri`](../../../lean/Upq/CompactTheory.lean#L115).

**Reference.** [Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), Chapter
I, §5, (5.16)–(5.17), applied to each general linear factor. The Lean hypothesis includes the
induced equivalence of the highest multiplicity spaces for a full isotypic subspace, as well as
vanishing for the other weights.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 12. Equivariant interpolation on a highest weight space

For two highest vectors of the same weight, an endomorphism commuting with the compact
differential can take the specified nonzero vector to the other vector.

**Lean declaration.** [`Upq.External.highestHom`](../../../lean/Upq/Interpolation.lean#L23).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
§§25.1–25.3. Identify the simple copies generated by the vectors by highest weight theory, then
extend the resulting map by zero on a compact complement.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 13. A simple lower-row submodule

A stable subspace containing a nonzero highest vector of weight $`(0,\delta)`$ contains the
simple lower representation of weight $`\delta`$, with trivial upper action.

**Lean declaration.** [`Upq.External.lowerCopy`](../../../lean/Upq/LowerMultiplicity.lean#L60).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 25.17 and §27.3, applied to the two factors. The upper weight zero gives the trivial
upper factor. The compatibility with the given stable subspace is included in the Lean
assumption.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 14. Multiplicity one of the Cartan summand

The tensor product of two simple compact types has finite support and its summand of summed
highest weight has multiplicity one.

**Lean declaration.** [`Upq.External.cartanProduct`](../../../lean/Upq/Schur.lean#L44).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Proposition 27.1 and §§25.1–25.3. In each row the summed highest weight space is the tensor
product of the two highest lines. The hypothesis includes the identification with the compact
comodule multiplicity.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 15. Extremal tensor-product inequalities

In each row of a tensor constituent, its $`i`$th coordinate is between the second factor's
$`i`$th coordinate plus the least coordinate of the first factor and the first factor's $`i`$th
coordinate plus the greatest coordinate of the second factor.

**Lean declaration.** [`Upq.External.tensorWeyl`](../../../lean/Upq/Schur.lean#L53).

**Reference.** [Fulton](https://arxiv.org/abs/math/9908012), §1, inequality (2), for Weyl's inequalities, and
Proposition 5 in §6.2 for the implication from tensor-product occurrence to the Hermitian
eigenvalue problem. The two bounds in Lean are the extremal-index inequalities, applied separately to
the two rows.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 16. Compatibility of the integrated lower action with intertwiners

At every compact point the integrated action on a rational lower type is isometric and
compatible with all the indicated differential intertwiners into the given Harish–Chandra
module.

**Lean declaration.** [`Upq.External.integrateLower`](../../../lean/Upq/CompactIntegral.lean#L17).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 9.12 on integration and uniqueness for connected groups, and §43 on descent through the
central kernel. Integral torus weights give descent to $`U(n)`$. The common action for all maps
and its agreement with the coaction evaluated at compact points are part of the assumption.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Invariant theory

### 17. Trace generators for the bidegree calculation

The invariant polynomial $`\mathrm{tr}(Y L(X)(Z))`$ of multidegree $`(n,1,1)`$ lies in the span
of products of traces along the specified paths of the two-vertex quiver.

**Lean declaration.** [`Upq.External.traceTheorem`](../../../lean/Upq/TraceTheorem.lean#L37).

**Reference.** [Le Bruyn–Procesi](https://doi.org/10.1090/S0002-9947-1990-0958897-0), Theorem
1, the generation of quiver invariants by traces of oriented cycles. See also
[Craw–Yamagishi](https://arxiv.org/abs/2312.08527), Theorem 1.1. Passing from infinitesimal to
group invariance and taking the prescribed multidegree are included in the Lean specialization.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 18. Contractions of vectors and covectors

After deleting the upper diagonal block, the homogeneous invariants for the upper general
linear group are spanned by monomials in pairwise contractions and entries of the untouched
lower block.

**Lean declaration.** [`Upq.External.vectorCovectors`](../../../lean/Upq/VectorCovectors.lean#L31).

**Reference.** [Craw–Yamagishi](https://arxiv.org/abs/2312.08527), Theorem 2.2, especially the
generators of type (b) for paths with endpoints at vertices where the group acts trivially.
This specializes the first fundamental theorem for vectors and covectors. The restriction to
the given homogeneous degree is part of the stated assumption.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Ordinary theta correspondence

### 19. A compatible family of ordinary oscillator lifts

At all sufficiently large ranks obtained by adjoining two opposite columns, the assumption
supplies one compatible polynomial realization, the compact harmonic decomposition, stable-
range reciprocity for the full lift, the infinitesimal character and least-degree types of the
simple quotient, and the convergent invariant pairing. It also relates the pairings at
successive ranks by the Gaussian factor specified in the Lean statement.

**Lean declaration.** [`Upq.External.oscillator`](../../../lean/Upq/OscillatorResults.lean#L19).

**Reference.**
[Folland](https://press.princeton.edu/books/ebook/9781400882427/harmonic-analysis-in-phase-space-pdf),
Chapter 4, for the oscillator model, direct sums and Gaussian matrix coefficients.
[Loke–Ma](https://arxiv.org/abs/1302.1031), Proposition 2.1 and (7)–(9), for stable-range
reciprocity.
[Paul](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf),
§2, in particular Lemma 2.5 and Theorem 2.11, for least degree and infinitesimal character.
[Sun–Zhu](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf),
Definition 2.2 and (2.1)–(2.3), for the matrix coefficient pairing. The simultaneous choice of
twists, maps, Haar measure and added-column normalizations is included in the assumption, as in
[the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §§3.1–3.5. [Full normalization
details](Oscillator.md).

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Normalized real parabolic induction

### 20. Existence of the normalized complete-flag module

Induction from the indicated characters of the complex factors of the isotropic flag Levi
yields a Harish–Chandra module with the given evaluation at the identity, compact restriction
and diagonal differential.

**Lean declaration.** [`Upq.External.flag`](../../../lean/Upq/ParabolicParameters.lean#L40).

**Reference.**
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1 for the
compact realization and covariance of normalized parabolic induction.
[Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), §2.2, Method II for the unitary-group block
parameters. The explicit diagonal shift and matching of actions with the Lean flag are the
conventions in [the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §§5.1–5.2.
[Principal-series conventions](PrincipalSeries.md).

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 21. Compact Frobenius reciprocity on a paired flag

The multiplicity of the lower-row compact type in the complete-flag induced representation
equals the dimension of the inducing circle weight space in that type.

**Lean declaration.** [`Upq.External.inducedMultiplicity`](../../../lean/Upq/CompactReciprocity.lean#L15).

**Reference.** Compact Frobenius reciprocity in the compact picture of
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1. For the
paired-circle and residual compact subgroup in this case, see [the Trapa–Vogan
manuscript](../../blueprint/Continuation.md), §5.2. The assumption identifies the corresponding
dimensions for the specified evaluation map.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 22. A nonzero support term for every occurring compact type

One block datum supplies an occurring base type and, for each occurring compact type, one
compatible Levi weight and one nonzero Blattner term with the stated root support. The
conclusion is existence of a term. The ensuing inequalities are proved in Lean.

**Lean declaration.** [`Upq.External.realParabolicSupport`](../../../lean/Upq/Parabolic.lean#L129).

**Reference.** [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), Theorem 2.3 and §2.2, Method
II, for the real standard module and its lowest compact type.
[Hecht–Schmid](https://doi.org/10.1007/BF01404112), the Blattner multiplicity formula for the
discrete-series factors. Compact restriction and Frobenius reciprocity use
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1. The
combination into the stated support condition is [the Trapa–Vogan
manuscript](../../blueprint/Continuation.md), §§2.2–2.3.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 23. The irreducible tempered module at zero radial parameter

For rectangles and trapezoids with trivial residual compact representation, the zero-parameter
flag module is irreducible and has the prescribed lowest compact type.

**Lean declaration.** [`Upq.External.temperedBlocks`](../../../lean/Upq/ParabolicParameters.lean#L46).

**Reference.** [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), Theorem 2.3 and §2.1,
Methods I and II. The count of tempered constituents is $`2^r`$ for $`r`$ parallelograms. Here
$`r=0`$. The diagonal parameters and residual representation are identified as in [the
Trapa–Vogan manuscript](../../blueprint/Continuation.md), §5.1.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 24. Continuous parameters for the upper-normalized list

The specified lowest type with trivial residual compact representation yields nonnegative
radial parameters, their infinitesimal-character entries, and the quotient identification
required in the upper-normalized construction.

**Lean declaration.** [`Upq.External.upperParameters`](../../../lean/Upq/ParabolicParameters.lean#L56).

**Reference.** [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), Definition 2.5 and §2.2,
Method II, and [Adams–van
Leeuwen–Trapa–Vogan](https://math.mit.edu/~dav/hermitianFormsSMF.pdf), Theorem 6.1 and
Proposition 6.6 for the designated quotient. The trivial residual factor and the coordinate
conversion are those of [the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §5.1.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 25. Survival of the lowest type in simple quotients

When the corresponding zero-parameter flag module is irreducible, its specified lowest type
occurs in every simple quotient of the standard module with parameters in the closed positive
chamber.

**Lean declaration.** [`Upq.External.lowestInQuotient`](../../../lean/Upq/ParabolicParameters.lean#L66).

**Reference.** [Adams–van
Leeuwen–Trapa–Vogan](https://math.mit.edu/~dav/hermitianFormsSMF.pdf), Proposition 6.6(1)–(4),
for final parameters, unique irreducible quotients and their lowest compact types. The
application to this fixed family of flags, including zero continuous parameters, is part of the
admitted statement in the conventions of [the Trapa–Vogan
manuscript](../../blueprint/Continuation.md), §§5.1 and 5.4.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 26. Opposite-parameter pairing and elementary intertwiners

The compact average and Lie actions are realized together with the unnormalized elementary cone
and plane intertwiners. The assumption includes the scalar identities on compact strings and
specialization by a nonzero leading Laurent coefficient.

**Lean declaration.** [`Upq.External.flagIntertwiners`](../../../lean/Upq/FlagIntertwiners.lean#L23).

**Reference.**
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1, Theorem
6.6 and Proposition 7.1, for the compact picture and meromorphic standard intertwiners.
[Howe–Tan](https://arxiv.org/abs/math/9301214), §4, for the harmonic transitions of $`U(M,1)`$.
[Garrett](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf), §2, for the
$`\mathrm{SL}_2(\mathbb C)`$ coefficients. The simultaneous comparison of these formulas in the
labelled axes is included, as in [the Trapa–Vogan manuscript](../../blueprint/Continuation.md),
§§5.3–5.5. [Exact coefficient conventions](PrincipalSeries.md).

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 27. A single exchange of adjacent flags

An unnormalized adjacent exchange intertwines the source and target Lie actions and has the
specified scalar on each compact string after evaluating in the two flag models.

**Lean declaration.** [`Upq.External.adjacentFlags`](../../../lean/Upq/AdjacentFlags.lean#L18).

**Reference.**
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), Theorem 6.6
and Proposition 8.5(v), for the standard operator and its composition properties.
[Garrett](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf), §2, for the
rank-one integral coefficient. The identification of the two flag evaluations at the fixed
labelled axes is the specialization in [the Trapa–Vogan
manuscript](../../blueprint/Continuation.md), §§5.3 and 5.5.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Cohomological ranges and induction in stages

### 28. Unitarity in the weakly fair range

The normalized right middle-degree induction of a unitary determinant character in the weakly
fair range is unitarizable. The conclusion needed here is unitarizability.

**Lean declaration.** [`Upq.Aq.External.weaklyFair`](../../../lean/Upq/Aq/WeaklyFair.lean#L126).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), Definition
0.52 and Theorems 0.53(b) and 0.54. The first theorem identifies the middle left and right
objects for a one-dimensional coefficient, and the second gives unitarity. The right
normalization is specified in [the Trapa–Vogan manuscript](../../blueprint/Continuation.md),
§21.2.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 29. Cohomology of a character in the mediocre range

For the admissibly ordered determinant character, the normalized cohomology is concentrated in
the compact middle degree. A nonzero middle degree is an irreducible Harish–Chandra module.

**Lean declaration.** [`Upq.Aq.External.trapa`](../../../lean/Upq/Aq/Transitivity.lean#L89).

**Reference.** [Trapa](https://www.math.utah.edu/~ptrapa/newestaql.pdf), Definition 3.4, Lemma
3.5(c), and Theorem 3.1(b)(i), (ii), (iv). The change from Trapa's left normalization to the
normalized right convention is included, as in [the Trapa–Vogan
manuscript](../../blueprint/Continuation.md), §§21.2 and 22.1.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 30. Concentration, irreducibility and unitarity in the good range

For an irreducible Harish–Chandra coefficient satisfying the strict good-range inequalities,
the normalized right induction is concentrated, its middle degree is irreducible and
Harish–Chandra, and a unitary coefficient gives a unitarizable result.

**Lean declaration.** [`Upq.Aq.External.good_range`](../../../lean/Upq/Aq/RangeTheorems.lean#L21).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), Theorems
0.50–0.51. See also [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), Definition 2.12 and
Theorem 2.13(a)–(b). The declaration uses the right functor from [the Trapa–Vogan
manuscript](../../blueprint/Continuation.md), §21.2.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 31. Concentrated inner cohomology and induction in stages

For compatible nested parabolics, concentration of the inner induction gives the asserted
isomorphism in the sum of the compact middle degrees. The concentration hypothesis concerns the
inner induction.

**Lean declaration.** [`Upq.Aq.External.inductionInStages`](../../../lean/Upq/Aq/Transitivity.lean#L104).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), Theorem
11.77, the composition-of-functors spectral sequence. The application uses its single possibly
nonzero row, as in [the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §22.1.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Langlands parameters and block recovery

### 32. Block data for a simple module of real infinitesimal character

The same irreducible module has a valid block datum with the associated lowest type, the
specified infinitesimal character up to permutation, and the designated induced-series
realization.

**Lean declaration.** [`Upq.Aq.External.classification`](../../../lean/Upq/Aq/BlockWitness.lean#L76).

**Reference.** [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), Definitions 2.1–2.2 and 2.5,
Theorem 2.3, and §2.2, Method I. Theorem 2.3 is the compact and tempered correspondence. The
real infinitesimal-character extension and identification with the FPP inducing coordinates use
§2.2 and the conventions of [the Trapa–Vogan manuscript](../../blueprint/Continuation.md),
§21.4.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 33. Real induction from the block parameters

For the specified datum without parallelograms, with all lower positions paired and trivial
residual upper factor, the same module appears as a subquotient of the stated normalized real
induction.

**Lean declaration.** [`Upq.Aq.External.methodII`](../../../lean/Upq/Aq/LargeFlag.lean#L21).

**Reference.** [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), §2.2, Method II and (5). The
choice of the residual compact string and the identification with the flag in Lean are the
specialization in [the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §21.4.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 34. Equality of the designated real Langlands parameters

Two designated simple modules are isomorphic precisely when the multisets of positive complex-
character parameters and of residual tempered blocks agree in the stated convention. This
includes the pairing of the entries removed by positive exponents and the orientation of each
surviving parallelogram.

**Lean declaration.** [`Upq.Aq.External.langlands`](../../../lean/Upq/Aq/RestoreLabels.lean#L67).

**Reference.** [Adams–van
Leeuwen–Trapa–Vogan](https://math.mit.edu/~dav/hermitianFormsSMF.pdf), Theorem 6.1 and
Proposition 6.6 for Langlands uniqueness. [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097),
Theorem 2.3 and §2.2, Method II for the compact and tempered blocks. The exact multiset
identity is the translation into the Lean parameter convention, including residual blocks at
zero exponents.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 35. Induction from three consecutive parts of a block datum

For the restored valid ordered datum, the simple constituent occurs as a subquotient of
normalized cohomological induction from the three specified parts, with compact characters on
the exterior factors.

**Lean declaration.** [`Upq.Aq.External.partition`](../../../lean/Upq/Aq/Recovery.lean#L24).

**Reference.** [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), §2.3, (6)–(7) and the
ensuing induction statement for a partition of a datum into consecutive parts. The restoration
of determinant parameters and the choice of the same constituent are included in the
assumption.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Euler classes and tensor identities

### 36. Compact Euler pairing for two mixed rectangles

The centered Euler multiplicity has the stated compact pairing with the alternating exterior
character. The assumption covers two ordered mixed rectangles, including zero dimensions, and a
middle Harish–Chandra coefficient on the only block that can contribute a shared compact
factor.

**Lean declaration.** [`Upq.Aq.External.compact_euler`](../../../lean/Upq/Aq/CompactEuler.lean#L178).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), (5.108a),
and [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), (24), for the compact Euler formula.
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 26.4, and [Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf),
Chapter I, §4, for the Weyl character formula and Cauchy decomposition. The two-rectangle
tensor adjunction with the distinguished middle coefficient is the admitted specialization of
[the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §22.3 and the compact
calculations for the lower enlargement.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 37. Tensoring the cohomological Euler class before projection

The centered Euler map takes the correct alternating value on inducing lines, has the declared
infinitesimal-character support, vanishes at a repeated entry in one Levi Weyl numerator, and
obeys the exterior tensor rule before central selection. The exterior operations use
composition factors of the actual tensor product.

**Lean declaration.** [`Upq.Aq.Pf.External.eulerInduction`](../../../lean/Upq/Aq/LeviTensor.lean#L112).

**Reference.** [the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §§22.2–22.3, for
the coinduction tensor identity, the filtration by Levi constituents, and the centered Euler
normalization. [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), (5.108a),
with the right-functor conventions specified in the manuscript.
[Trapa](https://www.math.utah.edu/~ptrapa/newestaql.pdf), proof of Lemma 8.1, for the analogous
generalized Verma calculation, and
[Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), Chapter I, §5, (5.17),
for exterior Pieri. The support, tensor identity and comparison with actual Euler classes are
retained together in the Lean assumption.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 38. Compatible compact Euler trace and real induction formulas

The first assertion identifies the compact trace with the Weyl numerator expression on ordered
tori. The second realizes ordinary normalized real induction with the exterior tensor identity,
character support, composition series and the prescribed compact multiplicities. Both use the
same exterior tensor operation.

**Lean declaration.** [`Upq.Aq.Pf.External.inductionFormulas`](../../../lean/Upq/Aq/CompactTests.lean#L120).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), (5.108a),
and [Wong–Zhang](https://doi.org/10.1093/imrn/rnae097), (24), for the compact Euler formula.
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 26.4,
[Conrad–Landesman](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf),
Theorem 15.3, and [Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf),
Chapter I, §5, (5.17), for the character calculation.
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1, and
[Adams–van Leeuwen–Trapa–Vogan](https://math.mit.edu/~dav/hermitianFormsSMF.pdf), Proposition
6.6, for the compact picture and real standard modules. The compatible two-formula statement,
including the ordered torus prescription and real tensor operation, is the unformalized input
from [the Trapa–Vogan manuscript](../../blueprint/Continuation.md), §§22.2–22.3 and §23.2.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Bibliography

- [First Signatures and Unitarity for U(p,q)](../../blueprint/Continuation.md). Manuscript, 14 December 2026. Section numbers follow this version.
- [Lie Groups and Lie Algebras](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf). P. Etingof, MIT notes, Spring 2024.
- [Symmetric Functions and Hall Polynomials](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf). I. G. Macdonald, second edition, Oxford University Press, 1995.
- [Eigenvalues, Invariant Factors, Highest Weights, and Schubert Calculus](https://arxiv.org/abs/math/9908012). W. Fulton, Bulletin of the American Mathematical Society 37 (2000), 209–249.
- [Semisimple Representations of Quivers](https://doi.org/10.1090/S0002-9947-1990-0958897-0). L. Le Bruyn and C. Procesi, Transactions of the American Mathematical Society 317 (1990), 585–598.
- [The Le Bruyn–Procesi Theorem Following Lusztig](https://arxiv.org/abs/2312.08527). A. Craw and R. Yamagishi, arXiv:2312.08527.
- [Harmonic Analysis in Phase Space](https://press.princeton.edu/books/ebook/9781400882427/harmonic-analysis-in-phase-space-pdf). G. B. Folland, Annals of Mathematics Studies 122, Princeton University Press, 1989.
- [Invariants and K-spectrums of Local Theta Lifts](https://arxiv.org/abs/1302.1031). H. Y. Loke and J.-J. Ma, arXiv:1302.1031.
- [First Occurrence for the Dual Pairs U(p,q), U(r,s)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf). A. Paul, Canadian Journal of Mathematics 51 (1999), 636–657.
- [Theta Correspondence and the Orbit Method](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf). B. Sun and C.-B. Zhu, Proceedings of the International Congress of Mathematicians 2022.
- [Intertwining Operators for Semisimple Groups, II](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf). A. W. Knapp and E. M. Stein, Inventiones Mathematicae 60 (1980), 9–84.
- [The Unitary Dual of U(n,2)](https://doi.org/10.1093/imrn/rnae097). K. D. Wong and H. Zhang, International Mathematics Research Notices 2024, 10678–10707.
- [A Proof of Blattner’s Conjecture](https://doi.org/10.1007/BF01404112). H. Hecht and W. Schmid, Inventiones Mathematicae 31 (1975), 129–154.
- [Unitary Representations of Real Reductive Groups](https://math.mit.edu/~dav/hermitianFormsSMF.pdf). J. Adams, M. van Leeuwen, P. Trapa and D. A. Vogan, Jr., Astérisque 417 (2020).
- [Homogeneous Functions on Light Cones: The Infinitesimal Structure of Some Degenerate Principal Series Representations](https://arxiv.org/abs/math/9301214). R. Howe and E.-C. Tan, Bulletin of the American Mathematical Society 28 (1993), 1–74.
- [Intertwinings among Principal Series of SL₂(C)](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf). P. Garrett, notes dated 17 July 2014.
- [Cohomological Induction and Unitary Representations](https://www.math.stonybrook.edu/~aknapp/books/kv.html). A. W. Knapp and D. A. Vogan, Jr., Princeton Mathematical Series 45, 1995.
- [Annihilators and Associated Varieties of A_q(λ) Modules for U(p,q)](https://www.math.utah.edu/~ptrapa/newestaql.pdf). P. E. Trapa, Compositio Mathematica 129 (2001), 1–45.
- [Math 210C. Compact Lie Groups](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf). B. Conrad and A. Landesman, Stanford lecture notes.
