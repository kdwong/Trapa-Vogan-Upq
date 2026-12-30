# Admitted results

The three principal results use **38 project axioms**. Each numbered entry
states what Lean assumes. **Reference** identifies the part supported by
the literature. **Additional assumption** identifies a construction,
specialization or compatibility condition that the citation alone does
not establish in the stated form. The count is a count of Lean declarations.
Several declarations combine multiple mathematical assertions.

The manuscript *First Signatures and Unitarity for U(p,q)*, dated
14 December 2026, supplies the numbering of the results being formalized.
**Manuscript location** records where the corresponding material occurs in
that text. It supplies no independent justification for an axiom.
See [Logical dependence of the principal results](dependence.md) for the
two directions of Theorem 1.3, the use of Theorem 18.1, and the scope of
the assumptions in §§3, 5, 22 and 23.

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
- [External bibliography](#external-bibliography)

## Compact groups and highest weights

### 1. The algebraic pair for $`U(p,q)`$

The standard algebraic pair exists in every rank with the matrix realization, the
complexification of the compact group, and the compact types specified in `UnitaryPair`. The
coordinate-ring and compact-type identifications are included in the assumption.

**Lean declaration.** [`Upq.External.standardPair`](../../../lean/Upq/StandardPair.lean#L9).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=147),
Theorem 25.17 and §27.3, for the integral highest weights of the two general linear factors.
See also [Wong–Zhang](https://arxiv.org/html/2401.15660v2), Theorem 2.3(a)–(b), for the
parametrization of compact types by block data.

**Additional assumption.** Existence of the full [algebraic
pair](../../../lean/Upq/Statement.lean#L23), including a separating family of compact real
points, the matrix coordinates, and the specified compact types in the ABPTV category. The
cited classification of compact types establishes only the labeling.

**Manuscript location.** §1, notation for the group and its compact types.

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
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=136),
Corollary 25.9, Proposition 25.10 and Corollary 25.11. The highest line of the Verma module
survives in its simple quotient. See §27.3 for the central character of the general linear
group.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 4. Isometric inclusion of a highest weight type

A nonzero highest vector in a rational compact module lies in an isometric equivariant copy of
its simple highest weight type.

**Lean declaration.** [`Upq.Angular.Space.External.highestCopy`](../../../lean/Upq/CompactHighest.lean#L25).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 18.9 for the semisimple Lie algebra, Corollary 25.13 and Theorem 25.17 for the
simple highest weight module, and §27.3 for the central action. In the isotypic component a
highest vector is a highest line tensored with a multiplicity vector. Schur’s lemma permits
an isometric normalization.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 5. Orthogonal decomposition of a compact module

A rational finite-dimensional compact module splits as an orthogonal sum of simple highest
weight modules.

**Lean declaration.** [`Upq.Angular.Space.External.complete`](../../../lean/Upq/OrthogonalTypes.lean#L17).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 18.9, Proposition 25.5, Theorem 25.17 and §27.3. First decompose by the scalar
action of the center. On each summand apply complete reducibility for the semisimple part.
The adjoint relations make orthogonal complements invariant.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 6. Dominance of all weights of a simple module

For the ordinary decreasing order, every weight has each initial partial sum at most the
corresponding partial sum of the highest weight.

**Lean declaration.** [`Upq.Angular.Space.External.dominance`](../../../lean/Upq/CompactPieri.lean#L40).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=136),
Corollary 25.9 and Proposition 25.10. The weights of the simple quotient differ from the
highest weight by sums of negative roots. Taking initial sums gives the assertion for type
A.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 7. One-box rules for the defining module and its dual

The tensor product of a simple compact type with the defining representation or its dual
admits an orthogonal decomposition whose highest weights are exactly the dominant
single-coordinate additions or subtractions, respectively.

**Lean declaration.** [`Upq.Angular.Space.External.pieri`](../../../lean/Upq/CompactPieri.lean#L34).

**Reference.**
[Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=84), Chapter I,
§5, (5.16)–(5.17). A determinant shift permits arbitrary integral weights. Duality gives the
subtraction rule. The classical rule gives multiplicity one. The [condition on the
types](../../../lean/Upq/CompactPieri.lean#L29) only requires the specified set of weights
to occur in an orthogonal decomposition.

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
Theorem 18.9, Corollary 25.13, Theorem 25.17 and §27.3, applied on finite-dimensional
invariant subspaces for the two factors.

**Additional assumption.** Agreement of the rational coaction and compact differential on
isotypic components and on both definitions of multiplicity, in the given coordinates.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 10. Isotypic projections in locally finite compact modules

A locally finite rational compact module admits canonical projections to its isotypic
components. The projections respect stable subspaces, have finite support on each vector, and
give the asserted highest-vector property on each isotypic component.

**Lean declaration.** [`Upq.External.compactResolution`](../../../lean/Upq/CompactTheory.lean#L110).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 18.9 for the semisimple part, Corollary 25.13 and §27.3. Apply the
finite-dimensional decomposition on each invariant subspace.

**Additional assumption.** Compatibility of the projections on the locally finite union and
the highest-vector property in the specified differential realization.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 11. One-box multiplicities for the product compact group

For an isotypic subspace and either the defining representation or its dual, the highest weight
spaces satisfy the single-box rule in the indicated row.

**Lean declaration.** [`Upq.External.compactPieri`](../../../lean/Upq/CompactTheory.lean#L115).

**Reference.** [Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), Chapter
I, §5, (5.16)–(5.17), applied to each general linear factor.

**Additional assumption.** The induced equivalence of the highest multiplicity spaces for a full isotypic subspace, as well as
vanishing for the other weights.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 12. Equivariant interpolation on a highest weight space

For two highest vectors of the same weight, an endomorphism commuting with the compact
differential can take the specified nonzero vector to the other vector.

**Lean declaration.** [`Upq.External.highestHom`](../../../lean/Upq/Interpolation.lean#L23).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 18.9, Corollary 25.13 and §27.3. In the isotypic component choose a linear map on
the multiplicity space taking the given nonzero vector to the other vector and extend it by
zero on all other components.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 13. A simple lower-row submodule

A stable subspace containing a nonzero highest vector of weight $`(0,\delta)`$ contains the
simple lower representation of weight $`\delta`$, with trivial upper action.

**Lean declaration.** [`Upq.External.lowerCopy`](../../../lean/Upq/LowerMultiplicity.lean#L60).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 25.17 and §27.3, applied to the two factors. The upper weight zero gives the trivial
upper factor.

**Additional assumption.** The embedding takes values in the specified stable subspace.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 14. Multiplicity one of the Cartan summand

The tensor product of two simple compact types has finite support and its summand of summed
highest weight has multiplicity one.

**Lean declaration.** [`Upq.External.cartanProduct`](../../../lean/Upq/Schur.lean#L44).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Corollary 25.9 and Proposition 25.10 for the weight bound and the highest line. The proof of
Proposition 27.1 gives the highest-vector argument for products of fundamental
representations. For two arbitrary simples the only contribution to the sum of their highest
weights is the tensor of the two highest lines.

**Additional assumption.** The identification of the resulting multiplicity with that of the
specified compact coaction, for both factors.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 15. Extremal tensor-product inequalities

In each row of a tensor constituent, its $`i`$th coordinate is between the second factor's
$`i`$th coordinate plus the least coordinate of the first factor and the first factor's $`i`$th
coordinate plus the greatest coordinate of the second factor.

**Lean declaration.** [`Upq.External.tensorWeyl`](../../../lean/Upq/Schur.lean#L53).

**Reference.** [Fulton](https://arxiv.org/abs/math/9908012), §1, inequality (2), and
Proposition 5 in §6.2. The latter passes from tensor-product occurrence for partitions to
Hermitian matrices with the specified spectra. Apply determinant shifts to make both highest
weights partitions. The scalar shifts cancel in the two inequalities. Use the upper Weyl
bound and apply it to the negatives of the matrices for the lower bound, separately in each
row.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 16. Compatibility of the integrated lower action with intertwiners

For each compact point there is one isometry of the rational lower type compatible with
all the indicated differential intertwiners into the given Harish–Chandra module.

**Lean declaration.** [`Upq.External.integrateLower`](../../../lean/Upq/CompactIntegral.lean#L17).

**Reference.**
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf),
Theorem 9.12 on integration from a simply connected group, and §43.1 on connected compact
groups. Integral torus weights give descent to $`U(n)`$.

**Additional assumption.** One isometry at a given point works simultaneously for all maps
and agrees through those maps with the evaluated coaction. The declaration requires only
this pointwise assertion.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Invariant theory

### 17. Trace generators for the bidegree calculation

The invariant polynomial $`\mathrm{tr}(Y L(X)(Z))`$ of multidegree $`(n,1,1)`$ lies in the span
of products of traces along the specified paths of the two-vertex quiver.

**Lean declaration.** [`Upq.External.traceTheorem`](../../../lean/Upq/TraceTheorem.lean#L37).

**Reference.** [Le Bruyn–Procesi](https://doi.org/10.1090/S0002-9947-1990-0958897-0), Theorem
1, the generation of quiver invariants by traces of oriented cycles. See also
[Craw–Yamagishi](https://arxiv.org/abs/2312.08527), Theorem 1.1.

**Additional assumption.** Passage from infinitesimal invariance to group invariance and
restriction to the specified multidegree in the given polynomial realization.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 18. Contractions of vectors and covectors

After deleting the upper diagonal block, the homogeneous invariants for the upper general
linear group are spanned by monomials in pairwise contractions and entries of the untouched
lower block.

**Lean declaration.** [`Upq.External.vectorCovectors`](../../../lean/Upq/VectorCovectors.lean#L31).

**Reference.** [Craw–Yamagishi](https://arxiv.org/abs/2312.08527), Theorem 2.2, especially the
generators of type (b) for paths with endpoints at vertices where the group acts trivially.
This specializes the first fundamental theorem for vectors and covectors.

**Additional assumption.** The homogeneous statement with the given differential condition
for invariance and the upper block deleted.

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
Chapter 4, for the metaplectic representation. [Loke–Ma](https://arxiv.org/abs/1302.1031),
Proposition 2.1 and its proof, (7)–(9), for the compact spectrum of the full stable-range
lift.
[Paul](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=4),
Theorem 2.2(2) (Howe) for minimal degree, Lemma 2.5 for the joint harmonics, and Theorem
2.11 (Przebinda) for infinitesimal characters.
[Sun–Zhu](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf#page=5),
Definition 2.2 and (2.1)–(2.3), for the convergent matrix coefficient pairing.

**Additional assumption.** The [five
conditions](../../../lean/Upq/OscillatorResults.lean#L19) refer to a single family,
including the specified dual of the harmonic evaluation map, the isometry in the least possible degree,
the twists, invariant Hermitian pairings for a possibly nonunitary source, and the Gaussian
identity for the inclusion at consecutive ranks with one fixed measure. See the
[normalizations](Oscillator.md). The [limit](../../../lean/Upq/OscillatorLimit.lean#L57) and
[sign transfer](../../../lean/Upq/StableSigns.lean#L28) are deduced in Lean.

**Manuscript location.** §§3.1–3.5, including the pairing (19) and the vacuum calculation
(20). The signature conclusions of Proposition 3.1 are excluded from the assumption.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Normalized real parabolic induction

### 20. Existence of the normalized complete-flag module

Induction from the indicated characters of the complex factors of the isotropic flag Levi
yields a Harish–Chandra module with the given evaluation at the identity, compact restriction
and diagonal differential.

**Lean declaration.** [`Upq.External.flag`](../../../lean/Upq/ParabolicParameters.lean#L40).

**Reference.**
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1, for
covariance and the compact realization of normalized parabolic induction.
[Wong–Zhang](https://arxiv.org/html/2401.15660v2), §2.2, Method II, for the parameters of
the complex factors.

**Additional assumption.** The [flag realization](../../../lean/Upq/NormalizedFlag.lean),
its diagonal differential, and the agreement of the chosen evaluation and compact action in
the given coordinates. See the [principal series conventions](PrincipalSeries.md).

**Manuscript location.** §§5.1–5.2.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 21. Compact Frobenius reciprocity on a paired flag

The multiplicity of the lower-row compact type in the complete-flag induced representation
equals the dimension of the inducing circle weight space in that type.

**Lean declaration.** [`Upq.External.inducedMultiplicity`](../../../lean/Upq/CompactReciprocity.lean#L15).

**Reference.**
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1, for
the compact picture, and
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=191),
Theorem 35.6 (Peter–Weyl). Taking the inducing isotypic component for the compact Levi in
the compact picture gives Frobenius reciprocity. The upper representation is trivial, so the
paired circles select the weight $`\gamma`$ in the lower representation.

**Additional assumption.** This dimension formula for the specified compact induction and
the compact coaction multiplicity in Lean.

**Manuscript location.** §5.2.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 22. A nonzero support term for every occurring compact type

One block datum supplies an occurring base type and, for each occurring compact type, one
compatible Levi weight and one nonzero Blattner term with the stated root support. The
conclusion is existence of a term. The ensuing inequalities are proved in Lean.

**Lean declaration.** [`Upq.External.realParabolicSupport`](../../../lean/Upq/Parabolic.lean#L129).

**Reference.** [Wong–Zhang](https://arxiv.org/html/2401.15660v2), Theorem 2.3 and §2.2,
Method II, for the standard module and its distinguished compact type.
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1, and
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=191),
Theorem 35.6, for compact restriction and reciprocity.
[Hecht–Schmid](https://doi.org/10.1007/BF01404112), Blattner’s formula for the remaining
discrete series.

**Additional assumption.** The simultaneous choice of one datum and, for each occurring
type, a weight, a compatible restriction to the paired circles and a nonzero Blattner term.
[The inequalities for the specified lowest type](../../../lean/Upq/Parabolic.lean#L143) are
proved from this support statement.

**Manuscript location.** §2.3, first part of the proof of Lemma 2.2.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 23. The irreducible tempered module at zero radial parameter

For rectangles and trapezoids with trivial residual compact representation, the zero-parameter
flag module is irreducible and has the prescribed lowest compact type.

**Lean declaration.** [`Upq.External.temperedBlocks`](../../../lean/Upq/ParabolicParameters.lean#L46).

**Reference.** [Wong–Zhang](https://arxiv.org/html/2401.15660v2), Theorem 2.3 and the
explanation of Methods I and II in §2.1. The number of tempered constituents is $`2^r`$ for
$`r`$ parallelograms. Here $`r=0`$.

**Additional assumption.** Identification of the zero-parameter flag with this tempered
induction for the given block data, including its specified lowest type. The [block
construction](../../../lean/Upq/UpperTrapezoids.lean) is proved in Lean.

**Manuscript location.** §5.1 and the zero-parameter case in §5.4.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 24. Continuous parameters for the upper-normalized list

The specified lowest type with trivial residual compact representation yields nonnegative
radial parameters, their infinitesimal-character entries, and the quotient identification
required in the upper-normalized construction.

**Lean declaration.** [`Upq.External.upperParameters`](../../../lean/Upq/ParabolicParameters.lean#L56).

**Reference.** [Wong–Zhang](https://arxiv.org/html/2401.15660v2), Definition 2.5, Method II
and the remarks at the end of §2.2, for real induction and the distinguished constituent.
[Adams–van Leeuwen–Trapa–Vogan](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32),
Theorem 6.1 and Proposition 6.6(2), for the quotient and its lowest types.

**Additional assumption.** The [parameter
assertion](../../../lean/Upq/ParabolicParameters.lean#L23) for the given upper-normalized
datum with trivial residual representation. It includes the endpoint formulas and the
quotient identification for every permitted ordering.

**Manuscript location.** §5.1.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 25. Survival of the lowest type in simple quotients

When the corresponding zero-parameter flag module is irreducible, its specified lowest type
occurs in every simple quotient of the standard module with parameters in the closed positive
chamber.

**Lean declaration.** [`Upq.External.lowestInQuotient`](../../../lean/Upq/ParabolicParameters.lean#L66).

**Reference.** [Adams–van
Leeuwen–Trapa–Vogan](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32), Theorem 6.1,
for uniqueness of the quotient of a standard module. Proposition 6.6(1)–(3) gives the
allowed parameters, occurrence of the lowest types in the quotient, and the criterion for a
final discrete parameter.

**Additional assumption.** The passage from irreducibility of the zero-parameter flag to
these hypotheses and the identification with the specified flags throughout the closed
chamber, including coincident and zero parameters.

**Manuscript location.** §§5.1 and 5.4.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 26. Opposite-parameter pairing and elementary intertwiners

The compact average and Lie actions are realized together with elementary cone and plane
intertwiners. Their scalar systems satisfy the prescribed nonvanishing and transition or
integral relations before normalization.

**Lean declaration.** [`Upq.External.flagIntertwiners`](../../../lean/Upq/FlagIntertwiners.lean#L23).

**Reference.**
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=30),
Theorem 6.6 and Proposition 7.1(i), (iii)–(iv), for meromorphic continuation, intertwining,
change of axes and adjoints of the unnormalized operators.
[Howe–Tan](https://arxiv.org/abs/math/9301214), §4, Lemma 4.1, for the unitary-group
harmonic transitions.
[Garrett](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf#page=3), §2, for
the $`\mathrm{SL}_2(\mathbb C)`$ integral.

**Additional assumption.** The [single family of
actions](../../../lean/Upq/InducedActions.lean), its compact pairing, and the elementary
coefficient relations in the labelled axes, including specialization at singular parameters.
See the [coefficient formulas](PrincipalSeries.md). The normalized opposition product is
constructed separately.

**Manuscript location.** §§5.3–5.5.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 27. A single exchange of adjacent flags

An unnormalized adjacent exchange intertwines the source and target Lie actions and has the
specified scalar on each compact string after evaluating in the two flag models.

**Lean declaration.** [`Upq.External.adjacentFlags`](../../../lean/Upq/AdjacentFlags.lean#L18).

**Reference.**
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=30),
Theorem 6.6 and Proposition 7.1(i), for the meromorphically continued unnormalized
intertwiner.
[Garrett](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf#page=3), §2, for
the rank-one integral on each compact type.

**Additional assumption.** A specialization with a nonzero system of coefficients satisfying
the stated homogeneous scalar relations, intertwining the given Lie actions and comparing
evaluations after the adjacent exchange. The [normalized scalar](../../../lean/Upq/PlaneCoefficients.lean) is
deduced from these relations.

**Manuscript location.** §§5.3 and 5.5.

**Used in.** [Theorem 1.1](../../../lean/Upq/Main.lean), [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Cohomological ranges and induction in stages

### 28. Unitarity in the weakly fair range

The normalized right middle-degree induction of a unitary determinant character in the weakly
fair range is unitarizable.

**Lean declaration.** [`Upq.Aq.External.weaklyFair`](../../../lean/Upq/Aq/WeaklyFair.lean#L126).

**Reference.**
[Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33),
Definition 0.52, Theorems 0.53(b) and 0.54. For a weakly fair line the middle left
and right inductions are isomorphic, and a unitary line gives a unitary middle induction.
These are the precise references for the unitarity assertion in the
[comment on the declaration](../../../lean/Upq/Aq/WeaklyFair.lean#L123).
See also [Wong–Zhang](https://arxiv.org/html/2401.15660v2), Theorem 5.1.

**Additional assumption.** The use of the normalized right functor of FPP in these
conventions. [The application to a given
presentation](../../../lean/Upq/Aq/WeaklyFair.lean#L134) is proved. No existence of a
presentation for an arbitrary unitary module is asserted.

**Manuscript location.** §21.2, convention for the right derived functor.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 29. Cohomology of a character in the mediocre range

For the admissibly ordered determinant character, the normalized cohomology is concentrated in
the compact middle degree. A nonzero middle degree is an irreducible Harish–Chandra module.

**Lean declaration.** [`Upq.Aq.External.trapa`](../../../lean/Upq/Aq/Transitivity.lean#L89).

**Reference.** [Trapa](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5), Theorem
3.1(b)(i), (ii), (iv), Definition 3.4 and Lemma 3.5(c). Part (i) gives concentration and
(iv) supplies the irreducible-or-zero conclusion for $`U(p,q)`$. Part (ii) gives unitarity
in the source. The Lean declaration only asks for concentration and, in the nonzero case,
the Harish–Chandra property and irreducibility. For Hermitian duality between the left
and right functors see [Knapp–Vogan, Proposition 0.43(b) and Theorem 0.44(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=25).
The inducing determinant line is unitary, hence isomorphic to its Hermitian dual.

**Additional assumption.** Identification with the specified normalized right functor,
including the determinant twist and the Harish–Chandra property. [Conjecture 1.1 in
Trapa](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=1) is not an input.

**Manuscript location.** §§21.2 and 22.1, including the range inequalities (114).

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 30. Concentration, irreducibility and unitarity in the good range

For an irreducible Harish–Chandra coefficient satisfying the strict good-range inequalities,
the normalized right induction is concentrated, its middle degree is irreducible and
Harish–Chandra, and a unitary coefficient gives a unitarizable result.

**Lean declaration.** [`Upq.Aq.External.good_range`](../../../lean/Upq/Aq/RangeTheorems.lean#L21).

**Reference.**
[Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=32),
Theorems 0.50(a), (b), (c′) and 0.51. See also
[Wong–Zhang](https://arxiv.org/html/2401.15660v2), Definition 2.12 and Theorem 2.13(a)–(b).

**Additional assumption.** The Harish–Chandra conclusion and identification of the
normalized right induction and good-range inequalities in the stated coordinates.

**Manuscript location.** §21.2, normalization. The [good-range check for the
enlargement](../../../lean/Upq/Aq/MiddleGood.lean) is proved.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 31. Concentrated inner cohomology and induction in stages

For compatible nested parabolics, concentration of the inner induction gives the asserted
isomorphism in the sum of the compact middle degrees. The concentration hypothesis concerns the
inner induction.

**Lean declaration.** [`Upq.Aq.External.inductionInStages`](../../../lean/Upq/Aq/Transitivity.lean#L104).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), Chapter
XI, §4, Theorem 11.77, the spectral sequence for induction in stages. See also
[Salamanca-Riba–Vogan](https://math.mit.edu/~dav/unitAMrev.pdf#page=18), Proposition 2.12
and the explanation following it, for the source of the spectral sequence.

**Additional assumption.** Its specialization to the [compatible nested
parabolics](../../../lean/Upq/Aq/Transitivity.lean#L104) in the normalized right convention.
Concentration of the inner induction leaves one row. The [compatibilities used
here](../../../lean/Upq/Aq/ConsecutiveStage.lean) are proved separately.

**Manuscript location.** §22.1, last paragraph.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Langlands parameters and block recovery

### 32. Block data for a simple module of real infinitesimal character

The same irreducible module has a valid block datum with the associated lowest type, the
specified infinitesimal character up to permutation, and the designated induced-series
realization.

**Lean declaration.** [`Upq.Aq.External.classification`](../../../lean/Upq/Aq/BlockWitness.lean#L76).

**Reference.** [Wong–Zhang](https://arxiv.org/html/2401.15660v2), Definitions 2.1–2.2 and
2.5, Theorem 2.3, and §2.2, Method I and the paragraph before Example 2.6. Theorem 2.3
concerns the compact and tempered correspondence. The paragraph in §2.2 treats all
irreducibles with real infinitesimal character.

**Additional assumption.** Simultaneous identification of the lowest type, matrix
infinitesimal character and [subquotient in FPP’s block
induction](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L235) for the
same module. This allows an inducing principal series. A weakly fair inducing line is not
supplied.

**Manuscript location.** §21.4, the recalled parametrization at the beginning of the proof
of Lemma 21.4.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 33. Real induction from the block parameters

For the specified datum without parallelograms, with all lower positions paired and trivial
residual upper factor, the same module appears as a subquotient of the stated normalized real
induction.

**Lean declaration.** [`Upq.Aq.External.methodII`](../../../lean/Upq/Aq/LargeFlag.lean#L21).

**Reference.** [Wong–Zhang](https://arxiv.org/html/2401.15660v2), §2.2, Method II, (5) and
the paragraph immediately following it, for real induction and selection by a lowest type.

**Additional assumption.** The identification with the specified flag module when the
residual group is compact and its parameter gives the trivial representation. The
[constraints on unpaired entries](../../../lean/Upq/Aq/Saturation.lean) and the [passage to
the quotient](../../../lean/Upq/Aq/GeneratedQuotient.lean) are proved.

**Manuscript location.** §21.4, real induction in the proof of Lemma 21.4.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 34. Equality of the designated real Langlands parameters

Two designated simple modules are isomorphic precisely when the multisets of complex
characters with positive real exponents and of residual tempered blocks agree in the stated
convention. This includes the pairing of the entries removed by positive exponents and the orientation of each
surviving parallelogram.

**Lean declaration.** [`Upq.Aq.External.langlands`](../../../lean/Upq/Aq/RestoreLabels.lean#L67).

**Reference.** [Adams–van
Leeuwen–Trapa–Vogan](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32), Theorem 6.1,
for uniqueness up to equivalence of Langlands parameters. See Proposition 6.6 for the
allowed continuous parameters and [Wong–Zhang](https://arxiv.org/html/2401.15660v2), Theorem
2.3 and §2.2, Method II, for compact and tempered blocks.

**Additional assumption.** The exact two-multiset criterion in the [block
convention](../../../lean/Upq/Aq/RestoreLabels.lean#L67), including removal of positive
exponents and retention of the orientations at zero. The [cancellation of the exterior
parameters](../../../lean/Upq/Aq/RestoreLabels.lean) is a separate deduction.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 35. Induction from three consecutive parts of a block datum

For the restored valid ordered datum, the simple constituent occurs as a subquotient of
normalized cohomological induction from the three specified parts, with compact characters on
the exterior factors.

**Lean declaration.** [`Upq.Aq.External.partition`](../../../lean/Upq/Aq/Recovery.lean#L24).

**Reference.** [Salamanca-Riba–Vogan, (2.3a)–(2.3h) and Theorem 2.13(a)–(b)](https://math.mit.edu/~dav/unitAMrev.pdf#page=17)
give the shifted lowest types and the distinguished irreducible subquotient for a
singularization of the compact parameter. [Knapp–Vogan, Proposition 0.48](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31)
gives the infinitesimal-character shift. For the block notation see
[Wong–Zhang, §2.3, (6)–(7)](https://arxiv.org/pdf/2401.15660v2#page=8).
The shift printed immediately after (7) differs from the one used here.
See the [calculation for three parts](dependence.md#the-shift-in-entry-35).

**Additional assumption.** The subquotient in Theorem 2.13(b) is identified in the
normalized right convention with the module carrying the restored block labels,
including the prescribed continuous parameters, the two determinant characters and
the specified middle constituent. The infinitesimal character alone cannot identify it.
[Restoration and separation](../../../lean/Upq/Aq/RestoreLabels.lean#L131)
and [recovery from an irreducible enlargement](../../../lean/Upq/Aq/Recovery.lean#L50)
are proved in Lean.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## Euler classes and tensor identities

### 36. Compact Euler pairing for two mixed rectangles

The centered Euler multiplicity has the stated compact pairing with the alternating exterior
character. The assumption covers two ordered mixed rectangles, including zero dimensions, and a
middle Harish–Chandra coefficient on the only block that can contribute a shared compact
factor.

**Lean declaration.** [`Upq.Aq.External.compact_euler`](../../../lean/Upq/Aq/CompactEuler.lean#L178).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), Chapter
V, §5, (5.108a), for the compact Euler formula.
[Wong–Zhang](https://arxiv.org/html/2401.15660v2), (24), records the **character** case
under concentration.
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=141),
Theorem 26.4, and [Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf),
Chapter I, §4, (4.3), supply the Weyl character and Cauchy identities.

**Additional assumption.** The [Euler pairing](../../../lean/Upq/Aq/Blattner.lean#L160) for
the specified two rectangles, with the tensor adjunction for a distinguished Harish–Chandra
factor when present. Wong–Zhang (24) alone does not cover such a coefficient. Concentration
is a hypothesis of the declaration. The [alternating
formula](../../../lean/Upq/Aq/Blattner.lean#L179) and its [application to the lower
enlargement](../../../lean/Upq/Aq/FramePairing.lean) are proved.

**Manuscript location.** §22.3, preceding (115), and the compact calculation in §30.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 37. Tensoring the cohomological Euler class before projection

The centered Euler map takes the correct alternating value on inducing lines, has the declared
infinitesimal-character support, vanishes at a repeated entry in one Levi Weyl numerator, and
obeys the exterior tensor rule before central selection. The exterior operations use
composition factors of the actual tensor product.

**Lean declaration.** [`Upq.Aq.Pf.External.eulerInduction`](../../../lean/Upq/Aq/LeviTensor.lean#L112).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), Chapter
V, §§2 and 5, for infinitesimal characters and the compact Euler formula, respectively.
[Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=84), Chapter I,
§5, (5.17), gives exterior Pieri. Compare
[Trapa](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=25), proof of Lemma 8.1, for a
filtration of a tensor product of a **generalized Verma module**.

**Additional assumption.** The [centered Euler
family](../../../lean/Upq/Aq/LeviTensor.lean#L56) with the specified values on lines,
singular vanishing, character support and **unprojected** tensor identity for both exterior
powers and their duals. This identity for the right derived functor is a separate input.
Neither (5.108a) nor Trapa’s Lemma 8.1 states it. [Central
selection](../../../lean/Upq/Aq/LeviTensor.lean#L81) is proved.

**Manuscript location.** §§22.2–22.3. See the [tensor
argument](dependence.md#the-two-induction-formulas).

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

### 38. Compatible compact Euler trace and real induction formulas

The compact Euler multiplicity is computed by a torus integral with the specified ordered
radii and finite Weyl characters. Normalized real induction satisfies a compatible tensor
rule, infinitesimal-character support, the required composition-series identity and a
necessary condition for compact occurrence.

**Lean declaration.** [`Upq.Aq.Pf.External.inductionFormulas`](../../../lean/Upq/Aq/CompactTests.lean#L120).

**Reference.** [Knapp–Vogan](https://www.math.stonybrook.edu/~aknapp/books/kv.html), Chapter
V, §5, (5.108a), for the compact Euler formula, and Chapter XI, §§1–2, for parabolic
induction.
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=141),
Theorem 26.4, and
[Conrad–Landesman](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=66),
Theorem 15.3, give the Weyl character and integration formulas. For real induction see
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), §1, for
the compact picture,
[Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=191),
Theorem 35.6, for Peter–Weyl, and
[Macdonald](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=84), Chapter I,
§5, (5.17), for exterior Pieri.

**Additional assumption.** The [compact trace with prescribed
radii](../../../lean/Upq/Aq/EulerTrace.lean#L285) and the [real induction
family](../../../lean/Upq/Aq/RealEuler.lean#L18) must hold for the **same** Euler and
exterior operations as in entry 37. The latter family includes the unprojected tensor
identity, support, composition factors at trivial residual weight, and the necessary
condition for compact occurrence. No cited theorem states this joint assertion.
[Translation](../../../lean/Upq/Aq/Translation.lean#L239) and the [signed matching
identity](../../../lean/Upq/Aq/CompactFormula.lean#L180) are deduced in Lean.

**Manuscript location.** §§22.2–22.3 and §23.2, before the evaluation of the multiplicities
in Lemma 23.3.

**Used in.** [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), [Corollary 1.4](../../../lean/Upq.lean).

## External bibliography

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
- [The Unitary Dual of U(n,2)](https://doi.org/10.1093/imrn/rnae097). K. D. Wong and H. Zhang, International Mathematics Research Notices 2024, 10678–10707. The links in the entries use [the authors’ text, version 2](https://arxiv.org/html/2401.15660v2).
- [A Proof of Blattner’s Conjecture](https://doi.org/10.1007/BF01404112). H. Hecht and W. Schmid, Inventiones Mathematicae 31 (1975), 129–154.
- [Unitary Representations of Real Reductive Groups](https://math.mit.edu/~dav/hermitianFormsSMF.pdf). J. Adams, M. van Leeuwen, P. Trapa and D. A. Vogan, Jr., Astérisque 417 (2020).
- [Homogeneous Functions on Light Cones: The Infinitesimal Structure of Some Degenerate Principal Series Representations](https://arxiv.org/abs/math/9301214). R. Howe and E.-C. Tan, Bulletin of the American Mathematical Society 28 (1993), 1–74.
- [Intertwinings among Principal Series of SL₂(C)](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf). P. Garrett, notes dated 17 July 2014.
- [Cohomological Induction and Unitary Representations](https://www.math.stonybrook.edu/~aknapp/books/kv.html). A. W. Knapp and D. A. Vogan, Jr., Princeton Mathematical Series 45, 1995.
- [Annihilators and Associated Varieties of A_q(λ) Modules for U(p,q)](https://www.math.utah.edu/~ptrapa/newestaql.pdf). P. E. Trapa, [Compositio Mathematica 129 (2001), 1–45](https://doi.org/10.1023/A:1013115223377).
- [Math 210C. Compact Lie Groups](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf). B. Conrad and A. Landesman, Stanford lecture notes.
- [On the Classification of Unitary Representations of Reductive Lie Groups](https://math.mit.edu/~dav/unitAMrev.pdf). S. A. Salamanca-Riba and D. A. Vogan, Jr., Annals of Mathematics 148 (1998), 1067–1133.
