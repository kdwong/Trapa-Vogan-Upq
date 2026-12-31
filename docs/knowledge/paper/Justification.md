# Deductions from the external theorems

The numbers refer to the [22 assumptions](admissions.md). Each entry
has a corresponding [statement printed by Lean](../../../lean/verification/axiom-statements.txt).
The arguments below explain the specializations and conventions. A proof
in mathematical prose leaves the formal status of an assumption unchanged.

| Entries | Argument |
| --- | --- |
| 1–3 | [Compact representations and invariant theory](#compact-representations-and-invariant-theory) |
| 4 | [Oscillator representations and the integral](#oscillator-representations) |
| 5–9, 16 | [Ordinary principal series, including chamber walls](#the-ordinary-principal-series) |
| 10 | [Intertwining integrals](#intertwining-integrals) |
| 11–14 | [Normalization and the three ranges](#normalization-and-the-three-ranges) |
| 15–18 | [Block labels, orientations and separated induction](#the-block-labels) |
| 19–22 | [Euler classes and finite characters](#euler-classes-and-finite-characters) |

## Compact representations and invariant theory

### Maximal compact subgroup

**Proposition.** Let $`p,q\geq 0`$ be integers, put $`J=\mathrm{diag}(I_p,-I_q)`$ and set
$$
G=U(p,q)=\{g\in\mathrm{GL}_{p+q}(\mathbb C):g^*Jg=J\}.
$$
The block diagonal subgroup $`K=U(p)\times U(q)`$ is a maximal compact subgroup of $`G`$.

**Proof.** If either rank is zero then $`G=K`$. Otherwise, a unitary matrix belongs
to $`G`$ precisely when it commutes with $`J`$, equivalently when it preserves
both eigenspaces of $`J`$. Thus $`G\cap U(p+q)=K`$, which is compact.

Suppose that $`H`$ is a compact subgroup of $`G`$ containing $`K`$. For every
$`g\in H`$ we have $`g^*=Jg^{-1}J\in H`$ since $`J\in K`$. Consequently all
integer powers of $`g^*g`$ belong to $`H`$ and are bounded. Each eigenvalue
$`\lambda`$ of this positive definite Hermitian matrix is positive, and
$`\lambda^m`$ is bounded for $`m\in\mathbb Z`$. Hence $`\lambda=1`$.
The spectral theorem gives $`g^*g=I`$, so $`g\in K`$ and $`H=K`$. $`\square`$

### Algebraic pair

The preceding proposition concerns the classical matrix group. The
[Lean assertion in entry 1](../../../lean/Upq/StandardPair.lean#L9) asks for the
existence of the following algebraic data in every rank.

**Construction for entry 1.** Put $`K=U(p)\times U(q)`$ and
$`K_{\mathbb C}=\mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)`$.
Take the real algebraic group of unitary matrices in each factor. After
complexification the matrix and its complex conjugate become independent
matrices $`A,B`$ subject to $`B^t A=I`$. Eliminating $`B`$ gives the
coordinate algebra $`\mathbb C[A_{ij},\det(A)^{-1}]`$. Matrix multiplication,
identity and inverse give the coproduct, counit and antipode. The compact
conjugation on complex points is $`A\mapsto(A^*)^{-1}`$.

Use $`\mathfrak{gl}_{p+q}(\mathbb C)`$ with conjugation
$`X\mapsto-JX^*J`$, where $`J=\mathrm{diag}(I_p,-I_q)`$.
The block diagonal inclusion and conjugation by block diagonal matrices
give the inclusion of the compact Lie algebra and the adjoint action.
Differentiating the latter gives the commutator. For the tangent modules
take the two off-diagonal matrix spaces with actions
$`(A,B)\cdot T=ATB^{-1}`$ and $`(A,B)\cdot U=BUA^{-1}`$.

The real points separate functions. Indeed, the Lie algebra of their
complex Zariski closure contains $`\mathfrak u(p)\oplus\mathfrak u(q)`$
and hence its full complex span. The ambient complex group is connected,
so the closure is the whole group. See also
[Jablonski, Lemma 4.18](https://math.ou.edu/~mjablonski/math/Jablonski-Thesis_main-04-10-2008.pdf#page=61).
With the usual compact topology the matrix entries and inverse determinants
are continuous. Choose the simple modules of the prescribed highest weights
as in the next paragraph. The [auxiliary assignment](../../../lean/vendor/FPP/ClassicalFPP/ExternalUnitarySignatures.lean#L27)
requires only an irreducible Harish–Chandra module at each valid datum.
One can choose the usual constituent on the admissible combinatorial
data and the trivial line elsewhere. Even the trivial line alone
witnesses the two required predicates. The conditions
relating a **specified** module to its datum occur separately in
[entry 15](admissions.md#15-block-data-for-a-simple-module-of-real-infinitesimal-character).
This observation concerns the logical strength of entry 1 alone.

### Compact representation theorems

**Lemma 1 (highest weight decomposition).** Let $`V`$ be a locally finite module
for $`\mathfrak{gl}_p\oplus\mathfrak{gl}_q`$ spanned by integral simultaneous
diagonal eigenvectors. For a dominant integral weight $`\mu`$, let $`L_\mu`$
be the simple module with highest vector $`v_\mu`$. Write $`H_\mu(V)`$ for
the vectors of weight $`\mu`$ killed by the strictly upper triangular
matrices in the two factors. Evaluation on $`v_\mu`$ identifies the
multiplicity space with $`H_\mu(V)`$, and there is a natural isomorphism

$$
 V\simeq\bigoplus_\mu L_\mu\otimes H_\mu(V).
$$

**Proof.** A vector in a finite-dimensional stable subspace is a finite
sum of weight vectors in the ambient space. Choose a diagonal element
separating the finitely many weights in that expression. Interpolation
in this element recovers each component inside the subspace. Thus the
center acts semisimply there. On each central eigenspace apply
[Etingof, Theorem 18.9](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=101)
to the semisimple factors. The highest weight theorem,
[Corollaries 25.9–25.13, Theorem 25.17 and §27.3](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=138),
gives the simple modules and their one-dimensional highest lines.
For a general linear factor one may translate an integral highest weight
to a partition and undo the translation by a determinant power. A factor
of rank zero has just the trivial type.

Evaluation gives the stated isomorphism on each finite-dimensional
submodule by Schur's lemma. These isomorphisms commute with inclusion.
Taking the union proves the assertion. In particular projection onto a
summand preserves every stable subspace and the expansion of every vector
has finite support. On the multiplicity factor any nonzero vector can
be sent to any prescribed vector by a linear endomorphism. A nonzero
highest vector with trivial first row gives the required copy of the
simple lower module, also inside any stable subspace containing it.
Tensoring the decomposition by the defining module or its dual leaves
the multiplicity factor unchanged. On a simple factor the one-box
Pieri rule gives precisely the permissible additions, and adjunction
gives the removals. See [Macdonald, I, §5, (5.16)–(5.17)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=84).

For the single-row spaces with $`E_{ij}^*=E_{ji}`$ the orthogonal
complement of a stable subspace is stable. A nonzero map from a simple
summand has adjoint times itself a positive scalar and can be normalized
to an isometry. Every other weight is obtained by subtracting positive
roots, each of which has nonnegative initial partial sums. Finally
a permutation matrix is the exponential of a skew-Hermitian matrix.
Exponentiating the differential implements the same permutation of
the matrix units isometrically by [Etingof, Theorem 7.5](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=46).
$`\square`$

**Lemma 2 (differential multiplicities and tensor products).** In any of the
[specified coordinates](../../../lean/Upq/Statement.lean#L23), the comodule and
compact Lie algebra notions of multiplicity agree. A lower-row
intertwiner commutes with the action at every given compact point.
For two simple compact types of highest weights $`\alpha,\beta`$, the
constituent of highest weight $`\alpha+\beta`$ has multiplicity one.
Each constituent of highest weight $`\gamma`$ satisfies
$`\alpha_{\min}+\beta_i\leq\gamma_i\leq\alpha_i+\beta_{\max}`$,
where the extrema are taken in the row containing $`i`$.

**Proof.** On a vector with coaction $`\sum_i v_i\otimes a_i`$, choose
the $`a_i`$ linearly independent. Coassociativity and the counit give a
finite-dimensional subcomodule spanned by the $`v_i`$ containing the
vector. The coordinate isomorphism identifies its action with an
algebraic representation of $`K_{\mathbb C}`$. The tangent inclusion in
the definition of the pair identifies its differential with the two rows
of matrix units. The characters of the diagonal torus are integral.

A differential intertwiner on a finite-dimensional domain has image in
a finite-dimensional subcomodule, by applying the preceding construction
to a basis and summing. It intertwines exponentials and hence all complex
points by connectedness. Equality on points implies equality of coactions
by separation. The same argument applies to invariant subspaces.
Consequently the source compact type is simple for the differential and
its given highest character differentiates to $`\mu`$. Lemma 1 identifies
the sum of images with the submodule generated by $`H_\mu(V)`$ and
identifies the space of comodule maps with that highest space. For a
lower-row module, integrate each summand by its determinant-twisted
polynomial representation. Evaluation at the lower component of the given
point is unitary by the adjoint relations. This is one operator for all
intertwiners.

In a tensor product the highest weight $`\alpha+\beta`$ has a single
line spanned by the tensor of the two highest vectors. For a constituent
of weight $`\gamma`$, take a highest vector of the tensor product and
a maximal first-factor weight among its nonzero components, in the
positive root order. Each simple raising operator acting on this first
factor kills that component, since cancellation would require a strictly
larger first-factor weight. Thus this weight is $`\alpha`$ and
$`\gamma-\alpha`$ is a weight of the second factor. Interchanging the
factors gives the other assertion. Permuting coordinates in each row and
using the first partial sum and the complementary partial sum bounds every
coordinate of a weight between the extreme coordinates of its highest
weight. Therefore $`\alpha_{\min}+\beta_i\leq\gamma_i\leq\alpha_i+\beta_{\max}`$
in each nonempty row. This proves the two extremal inequalities.
$`\square`$

**Lean proofs.** The following proofs use no project axioms.
The proofs adapt the arguments of Tau Ceti on
[generation and uniqueness](https://github.com/TauCetiProject/TauCeti/blob/9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632/TauCeti/Algebra/Lie/GeneralLinear/Uniqueness.lean),
[rank-one dominance](https://github.com/TauCetiProject/TauCeti/blob/9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632/TauCeti/Algebra/Lie/GeneralLinear/Existence.lean) and
[the one-box rule](https://github.com/TauCetiProject/TauCeti/blob/9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632/TauCeti/Algebra/Lie/GeneralLinear/Pieri.lean) to the matrix units of this project. The [quotient argument](../../../lean/Upq/CompactQuotient.lean)
uses [Casimir eigenvalues](../../../lean/Upq/CompactSeparation.lean) to
[lift highest vectors](../../../lean/Upq/CompactLifting.lean). Evaluation on a highest
vector [identifies multiplicities](../../../lean/Upq/CompactEvaluation.lean).
[Contraction of highest tensors](../../../lean/Upq/HighestTensor.lean) and the
[coordinate bounds](../../../lean/Upq/CompactExtremes.lean) prove the tensor assertions. For the spectral formulation see [Fulton, §6.2, Proposition 5](https://arxiv.org/pdf/math/9908012#page=23) and [§1, inequality (2)](https://arxiv.org/pdf/math/9908012#page=3).

| Assertion | Proof |
| --- | --- |
| Existence of a compact type | [`Upq.Angular.Space.External.simple`](../../../lean/Upq/CompactExistence.lean#L65) |
| Dimension of the highest weight space | [`Upq.Angular.Space.External.highestLine`](../../../lean/Upq/TauCetiLower.lean#L121) |
| Isometric inclusion of a highest weight type | [`Upq.Angular.Space.External.highestCopy`](../../../lean/Upq/TauCetiIsometry.lean#L21) |
| Orthogonal decomposition of a compact module | [`Upq.Angular.Space.External.complete`](../../../lean/Upq/CompactDecomposition.lean#L78) |
| Dominance of all weights of a simple module | [`Upq.Angular.Space.External.dominance`](../../../lean/Upq/TauCetiLower.lean#L87) |
| One-box rules for the defining module and its dual | [`Upq.Angular.Space.External.pieri`](../../../lean/Upq/SinglePieri.lean#L149) |
| Unitary implementation of a permutation of coordinates | [`Upq.Angular.Space.External.permutation`](../../../lean/Upq/CompactPermutation.lean#L103) |
| Highest weight spaces for the compact differential | [`Upq.External.hcDifferential`](../../../lean/Upq/CompactTheory.lean#L11) |
| Isotypic projections in locally finite compact modules | [`Upq.External.compactResolution`](../../../lean/Upq/CompactResolution.lean#L165) |
| One-box multiplicities for the product compact group | [`Upq.External.compactPieri`](../../../lean/Upq/ProductPieri.lean#L41) |
| Equivariant interpolation on a highest weight space | [`Upq.External.highestHom`](../../../lean/Upq/CompactInterpolation.lean#L157) |
| A simple lower-row submodule | [`Upq.External.lowerCopy`](../../../lean/Upq/LowerMultiplicity.lean#L62) |
| Multiplicity one of the Cartan summand | [`Upq.External.cartanProduct`](../../../lean/Upq/Schur.lean#L76) |
| Extremal tensor-product inequalities | [`Upq.External.tensorWeyl`](../../../lean/Upq/Schur.lean#L92) |
| Compatibility of the integrated lower action with intertwiners | [`Upq.External.integrateLower`](../../../lean/Upq/CompactIntegration.lean#L152) |

### Invariant polynomials

**Entries 2–3.** For a polynomial killed by the infinitesimal action
of the matrix units, differentiation along $`\exp(tA)`$ at every point
gives zero for each acting matrix $`A`$. The complex general linear
groups are connected, so the polynomial is invariant. In
[Craw–Yamagishi, Theorem 2.2](https://arxiv.org/pdf/2312.08527#page=5),
a cycle in the two moving vertices becomes a trace with the two
projections $`(I\pm J)/2`$ inserted. Distributing these projections gives
the words of entry 2. With one moving vertex, first restrict to the
invariant subspace where its loop is zero, as permitted by the deletion
hypothesis. Every path between fixed endpoints is a product of the
stationary loop and two-arrow excursions. Their entries are precisely
those of $`D`$ and $`CB`$ in entry 3. Empty vertices contribute no
positive-length paths through them. The [multidegree argument](../../../lean/Upq/GradedSpan.lean)
is proved in Lean.

## Oscillator representations

**Entry 4.** Write $`G=U(p,q)`$, $`K=U(p)\times U(q)`$, $`G'=U(r,s)`$
and $`K'=U(r)\times U(s)`$. Fix an irreducible Hermitian source $`X`$
as in [the datum](../../../lean/Upq/Datum.lean#L11). The invariant
Hermitian form is nonzero by positivity on the prescribed lowest type.
Its radical is an invariant submodule and hence zero by irreducibility.
Unitarity is unnecessary. Fix
$`a,b\in\mathbb Z`$ and take $`r,s\ge p+q`$, $`r-s=a-b`$.
Use the oscillator representation on the polynomial space $`\mathcal P`$
with the scalar twists described below. In ordinary
coordinates the vacuum weights on the source are
$`((r-s)/2,(s-r)/2)`$ on the two factors, and on the target
$`((p-q)/2,(q-p)/2)`$. Adding $`(a+b)/2`$ on the source and
$`(q-p)/2`$ on the target gives $`(a,b)`$ and $`(0,q-p)`$,
respectively. Half-integral characters are taken on the covering groups
before descent. In each pair of opposite added columns the two source
vacuum characters cancel.

### Harmonic evaluation

**Lemma 3 (the algebraic quotient and the evaluation map).** Put
$`B=\mathcal P\otimes X^\vee`$, $`P=B^K`$ and
$`T=B/\mathfrak g B`$, where $`\mathfrak g B`$ is the span of the
diagonal action of the complexified source Lie algebra. Let
$`q:B\to T`$ be the quotient and $`\pi=q|_P`$. Then the dual of
the restriction of $`\pi`$ to a harmonic highest space of least possible degree
is the restriction map of compact Frobenius reciprocity.

**Proof.** On any finite-dimensional compact submodule, the span of
the compact infinitesimal relations contains every nontrivial simple
summand. The compact group is connected. Thus taking the quotient by
the Lie algebra already imposes the compact coinvariant relations, and
$`P`$ maps onto $`T`$. Use the see-saw pair and notation of
[Loke–Ma, Proposition 2.1 and (7)–(9)](https://arxiv.org/pdf/1302.1031#page=7).
For a fixed $`K'`$-type $`\sigma'`$, let $`L(\sigma)`$ be its multiplicity
module in the oscillator representation, with harmonic generating
space $`\sigma`$. In the stable range, (8) identifies this module on
the source with $`U(\mathfrak g)\otimes_{U(\mathfrak k)}\sigma`$.
For a map $`A:L(\sigma)\to X`$ of source modules the corresponding
functional on the multiplicity space of the given type is

$$
 [v\otimes\ell]\longmapsto\ell(Av).
$$

It vanishes on the diagonal infinitesimal relations by contragredience.
Conversely, currying an invariant functional gives such a map because
its compact-finite values in $`(X^\vee)^*`$ belong to $`X`$ by admissibility.
Restricting before taking the quotient amounts to evaluating this same
functional on $`(1\otimes w)\otimes\ell`$ for $`w\in\sigma`$ and taking
compact invariants. This is exactly $`A\mapsto A|_\sigma`$, bijective
by the induced-module description. Absent target types give zero on
both sides. The finite-length and simple-quotient assertions are
[Howe's theorem as recalled by Loke–Ma, §1.1](https://arxiv.org/pdf/1302.1031#page=1).
$`\square`$

For the identification in least degree in this argument, subtract the vacuum
weight in each column. If the defining and dual degrees are $`u,v`$,
the weight is $`u-v`$ and degree is $`u+v`$. Equality in
$`|u-v|\leq u+v`$ precludes a contraction in that column.
The harmonic summand of (7) is obtained in this degree by the Cauchy
decomposition of the defining and dual variables and the highest tensor
component on each target factor. The positive and negative partitions
occupy disjoint ends of the row since $`r,s\ge p+q`$.
The four source factors thus have length bounds $`p,q,q,p`$ as in
[the target weights](../../../lean/Upq/Shapes.lean#L30). The compact multiplicity
is that in the tensor product of the translated positive and negative
weights, [as defined here](../../../lean/Upq/Schur.lean#L109).
With the positive Fock metric take orthonormal bases of the compact
intertwining spaces. Schur orthogonality makes distinct copies orthogonal.
Identification of $`X^\vee`$ with the conjugate of $`X`$ by the
nondegenerate invariant form reverses the two arguments of the form.
Normalizing the compact maps on a unit highest vector removes the
positive scalar from Schur's lemma. This gives the orthogonal embeddings
required in [the Schur assertion](../../../lean/Upq/OscillatorResults.lean#L122).

For the simple quotient use [Paul, Theorem 2.2(2), Lemma 2.5 and
Theorem 2.11](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=4).
The source degree is the sum of absolute deviations from $`(a,b)`$.
For each occurring source type of minimum degree split its two rows,
after subtracting the vacuum, into positive partitions and reversed
negative partitions. In Paul's joint harmonics the first target row
takes the positive upper and negative lower parts, the second the
positive lower and negative upper parts, with zero padding between
them before adding the target vacuum. The two rows have enough places
by the stable range inequalities. Howe's minimum-degree assertion
applies to each such type and the simple quotient is unique.
To transfer an infinitesimal character subtract the source twist,
append $`\rho_{r+s-p-q}`$ and add the target twist to all entries.
[The resulting coordinate equality](../../../lean/Upq/ThetaStage.lean#L18)
is proved in Lean.

### Simple quotients

Use Howe's theorem on types of least polynomial degree, the explicit joint harmonics and Przebinda's infinitesimal-character correspondence as recorded in [Paul, Theorem 2.2(2), Lemma 2.5 and Theorem 2.11](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=4). Before the twists, the character correspondence appends $`\rho_{r+s-N}`$. [The calculation with the two twists](../../../lean/Upq/ThetaStage.lean) identifies this expression with (18). Minimality of $`\tau`$ for the polynomial degree and minimality of $`\Phi\tau`$ for the shifted compact norm are separate conclusions of the Lean proof.

### Convergence for Hermitian sources

**Lemma 4 (one convergence threshold and one measure).** For this fixed
source and these twists there is an integer $`N`$ such that the invariant
matrix coefficient integral converges absolutely for all the above ranks
with $`r+s\geq N`$. Its restriction to algebraic tensors annihilates
$`\mathfrak g B`$ in either argument.

**Proof.** Use the [Casselman–Wallach globalization, Bernstein–Krötz,
Theorem 10.6 and §10.4](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf#page=45)
of the source. For the untwisted oscillator take the source with the
inverse source twist, so that its contragredient contributes the source
twist in the tensor product. Equivalently one can work with the
ordinary source and the twisted oscillator. Its absolute growth is independent
of the ranks since the twists are unitary. In the notation of
[Sun–Zhu, §2, pp. 4–5](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf#page=4),
$`\mathbb D=\mathbb C`$ gives $`\nu_V=p+q-1`$.
For a positive Cartan element $`a_t`$ with coordinates $`t_i\geq0`$,
$`1\leq i\leq d=\min(p,q)`$, the eigenvalues on the complexified
real space are $`e^{t_i},e^{-t_i}`$ each twice, with remaining eigenvalues
one. Thus

$$
 \Psi_V(a_t)=\prod_{i=1}^d\cosh(t_i/2)^{-2}.
$$

Moderate growth bounds the coefficients by continuous seminorms times
$`C\exp(A\sum_i t_i)`$ for some $`A\geq0`$ independent of the vectors.
Indeed continuity of the contragredient pairing bounds it by
a product of two continuous seminorms. Moderate growth for the
seminorm in the translated argument bounds its translates by a fixed
power of the larger of the matrix norm and the inverse matrix norm
times another seminorm. The norms of $`a_t`$ and its inverse grow at most exponentially
in $`\max_i t_i`$. Since $`\Psi_V^{\nu_V}\ll\Xi_V`$ and
$`\Psi_V(a_t)\leq 4^d\exp(-\sum_i t_i)`$, the source is
$`(-A-\nu_V)`$-bounded after increasing the seminorms. Hence **any**
integer $`N>A+2\nu_V`$ suffices for Definition 2.2.
This is a sufficient bound, with no optimality assertion.

Apply [Sun–Zhu, (2.1)–(2.2)](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf#page=5).
On elementary algebraic tensors define

$$
 H(x,y)=\int_G\langle gx,y\rangle_B\,dg ,
$$

where the bracket is the oscillator metric tensored with the
contragredient Hermitian form. The smooth pairing is continuous. The invariant Hermitian identification
of the source with its Hermitian dual extends by Casselman–Wallach
globalization. Changing $`g`$ to $`g^{-1}`$ gives Hermitian symmetry.
Left and right translation of the integration variable show invariance
under the smaller group in the two arguments separately. Differentiate
these identities of continuous pairings on smooth vectors. The first
gives $`H(Zv,w)=0`$ and the second $`H(v,Zw)=0`$. The commuting larger
group preserves the form. Restrict to the algebraic tensors and take
the quotient map of Lemma 3. Only $`\ker q\subseteq\mathrm{rad}H`$
is required. This argument uses no equality of smooth and algebraic theta
lifts and no assertion of positivity of the source on all types.

For $`x,y\in P`$ the integrand is bi-$`K`$-invariant. Push forward one
fixed Haar measure to a closed Cartan chamber and average its translates
over the finite restricted Weyl group to obtain $`\mu`$ on $`\mathbb R^d`$.
The Cartan projection is proper since $`K`$ is compact. This proves local finiteness. Every nonempty
open set contains a nonempty open subset in a chamber interior. Its
translate into the chosen chamber has a nonempty open inverse image in
the group. Positivity follows from
full support of Haar measure. For $`x,y\in P`$ set

$$
 C(x,y;t)=\mathrm{Re}\langle a_t x,y\rangle_B.
$$

The integral over the whole Cartan space of $`C(x,y;t)`$ equals $`\mathrm{Re}H(x,y)`$
by this choice of measure and Weyl invariance. The integrand is
continuous at zero and equals the real part of the tensor form there.
The measure depends only on the smaller group. This proves the claimed
uniformity. $`\square`$

**A finite measure.** By $`\sigma`$-finiteness there exists a strictly positive integrable density. Replacing that density by one on the open unit ball preserves integrability, since the closed ball is compact. Denote the new density by $`h`$. The [finite measure](../../../lean/Upq/OscillatorResults.lean#L14) $`d\nu=h\,d\mu`$ has full support. Dividing every coefficient by $`h`$ [preserves the integrals](../../../lean/Upq/OscillatorResults.lean#L73), the values at zero and continuity there.

### Adding opposite columns

**Lemma 5 (opposite columns).** Let $`j`$ denote inclusion by the two
unit constant polynomials in new columns of opposite signs. Then

$$
 C_{r+1,s+1}(jx,jy;t)=
 \left(\prod_{i=1}^d\cosh(t_i)^{-2}\right) C_{r,s}(x,y;t).
$$

**Proof.** Orthogonal sums of oscillator spaces give tensor products,
and reversing the symplectic form gives the conjugate oscillator
representation. Thus the two vacuum factors multiply to the squared
modulus of the one-column coefficient. A single hyperbolic plane in
that column has two expanding real directions of exponent $`t_i`$
and two reciprocal directions. By [He, (1) and the determinant
calculation on p. 11](https://www.math.lsu.edu/~hongyu/pub/fun_thetaf.pdf#page=11)
the squared modulus is the product of $`\mathrm{sech}`$
over the two symplectic Cartan coordinates. Equivalently, the inner
product of the unit Gaussian $`\pi^{-1/4}e^{-x^2/2}`$ and its unitary
dilate $`e^{t/2}\pi^{-1/4}\exp(-e^{2t}x^2/2)`$ is
$`(2e^t/(1+e^{2t}))^{1/2}=(\cosh t)^{-1/2}`$. Two real directions
and the conjugate column give the displayed factor. The fixed directions
give one. For the existential sequence in
[the precise assertion](../../../lean/Upq/OscillatorResults.lean#L97) take
$`u_i(k)=\mathrm{sech}^2(t_i)\tanh^{2k}(t_i)`$.
Its sum is one by the geometric series. This also covers $`t_i=0`$.
Inclusion preserves old compact matrix units and degrees, and the new
diagonal entries act by their vacuum weights. $`\square`$

The classical arguments specify compatible choices for the algebraic
realization. The [formula assumed in Lean](../../../lean/Upq/OscillatorResults.lean#L192)
is existential. The graded space, coefficient functions and quotient
there are specified by their properties. Constructing these objects
inside Lean remains separate from proving their consequences.

## The ordinary principal series

**Lemma 6 (entries 5, 7–10 and 22).** Fix the labelled paired axes,
the angular characters, the real exponents and the flag order. Any
[module satisfying the flag conditions](../../../lean/Upq/NormalizedFlag.lean#L38)
is isomorphic to the normalized induced Harish–Chandra module, by a
unique compact intertwiner preserving evaluation. The intertwiner
respects the full Lie algebra action.

**Proof.** Put $`K=U(p)\times U(n)`$, $`p\ge n`$, and
$`K_M=U(p-n)\times U(1)^n`$. The character on the first factor
is trivial. On the circles it is $`\chi_\gamma(z)=\prod_i z_i^{\gamma_i}`$.
Use left covariance and right translation. By
[Vogan, Definition 4.1.11 through (4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80),
restriction of normalized induction to $`K`$ gives the compact induction
with evaluation at the identity. The two opposite isotropic lines of
the pair in position $`j`$ (starting at zero) occupy places $`j`$
and $`p+n-1-j`$. The half-modulus contributes
$`\pm(p+n-1-2j)/2`$. The character
$`(z/|z|)^{\gamma_i}|z|^{2\nu_i}`$ contributes
$`\gamma_i/2\pm\nu_i`$. Strictly upper blocks in the isotropic order
act trivially on the evaluating line, and the residual compact action is trivial. These are precisely the seven differential conditions. Finite length
for this choice of induction follows from [Vogan, Lemma 3.2](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-exposition-of-salamanca-vogan.pdf#page=8).
This constructs the ordinary witness for entry 5.

For an arbitrary flag let $`e`$ denote its evaluation. On a
finite-dimensional compact submodule the Levi differential condition
integrates to covariance by connectedness of $`K_M`$. Send $`v`$ to
the function $`k\mapsto e(kv)`$. For each simple $`K`$-module $`W`$,
composition with this map identifies the two spaces of maps from
$`W`$ with $`\mathrm{Hom}_{K_M}(W,\chi_\gamma)`$, by
[the universal property](../../../lean/Upq/FlagCoordinates.lean#L40)
and compact Frobenius reciprocity. It is therefore an isomorphism by
Lemma 1. Evaluation on every translate forces uniqueness.

Write $`\mathfrak b`$ for the complexified real flag parabolic and
$`\lambda`$ for the character differential including the half-modulus.
The Iwasawa decomposition gives $`\mathfrak g=\mathfrak b+\mathfrak k`$.
For $`Z\in\mathfrak g`$ and $`k\in K`$ write
$`\mathrm{Ad}(k)Z=B+C`$ with $`B\in\mathfrak b`$ and
$`C\in\mathfrak k`$. Compatibility of the compact and Lie actions gives

$$
 e(kZv)=\lambda(B)e(kv)+e(Ckv).
$$

The two terms together are independent of the decomposition by compact
Levi covariance. The same equation holds in the ordinary induced module.
The compact isomorphism respects both terms and all evaluations, so it
intertwines $`Z`$. A different assignment of paired upper axes is
conjugate by an upper permutation matrix. This proves the assertion
with the labelled axes held fixed, and gives the corresponding transport
when the axes change. $`\square`$

**Compact Frobenius reciprocity.** Let $`L_\delta`$ be the simple lower compact
module of highest weight $`\delta`$. For trivial residual compact type,
the multiplicity of $`1\boxtimes L_\delta`$ in the flag module equals
$`\dim L_\delta[\gamma]`$, where brackets denote the torus weight space.
This follows from the compact universal property and the
[highest weight results](#compact-representation-theorems). The proof
in [`Upq.External.inducedMultiplicity`](../../../lean/Upq/CompactReciprocity.lean#L63) uses no project axioms.

### Support on restriction

**Entry 6.** Choose the datum of the given irreducible module once
by [Wong–Zhang, §§2.1–2.2, Method II](https://arxiv.org/pdf/2401.15660v3#page=5).
Here remove *all* the pairs, even those of exponent zero. The remaining
one-position blocks have distinct contents, so the residual inducing
module is a discrete series, with the trivial representation for the
empty factor. The chosen lowest type occurs in the given constituent.
For every occurring type $`V_\mu`$, exactness of compact restriction
and complete reducibility give a nonzero compact Levi map from
$`V_\mu`$ to the inducing representation. Choose an irreducible summand
in its image on the residual compact group and lift its highest vector
equivariantly, using compact semisimplicity. Decompose the lift under the
full diagonal torus. Every nonzero component restricts to the same Levi torus
weight since the Levi torus is a subtorus. For any such weight
$`\omega`$, the two entries on each paired circle sum to twice the
content and each unpaired entry is the corresponding coordinate of the
residual highest weight $`\nu`$. The assignment of axes supplies the
bijections in [the restriction condition](../../../lean/Upq/Parabolic.lean#L45).
Highest weight theory gives $`\mu-\omega`$ in the positive compact root
cone with integral coefficients. The [Hecht–Schmid formula](https://doi.org/10.1007/BF01404112)
for the nonzero residual multiplicity has at least one nonzero partition
number. In [Baldoni–Vergne, §2.2, (1)](https://webusers.imj-prg.fr/~michele.vergne/publications/discreteseries.pdf#page=13)
the compact parameter is the highest weight plus the compact half-sum.
The Weyl element of a nonzero term, extended by the identity on the
blocks with no residual position,
gives the required noncompact root sum. More explicitly, if $`\kappa`$
is the residual discrete series parameter and $`\rho_c,\rho_n`$ are the
compact and noncompact half-sums in its positive system, this term has

$$
 w(\nu+\rho_c)-(\kappa+\rho_n)
   =\sum_{\alpha\ {\rm positive\ noncompact}} n_\alpha\alpha,
 \qquad n_\alpha\in\mathbb N.
$$

The [base weight](../../../lean/Upq/Unpaired.lean#L29) is
$`\kappa+\rho_n-\rho_c`$. Extend the three weights by zero on blocks
without an unpaired position. The block indices increase with content,
so a positive noncompact root has the form $`e_i-e_j`$ with $`j<i`$
and opposite row signs, precisely [the root test](../../../lean/Upq/Parabolic.lean#L22).
The residual highest weight plus the compact half-sum is dominant on
each residual row, giving the other inequality in the same test.
The empty root system contributes
the empty partition. Only the choice of the compact summand and its
weight depends on $`\mu`$.

### Blocks without parallelograms

**Entries 7–8 and 16.** Put $`d=p-n`$. Group the equal doubled contents
$`b`$ in [the ordered lists](../../../lean/Upq/UpperTrapezoids.lean#L20).
Each occurrence in the paired list contributes one position to each row.
A single unmatched occurrence contributes an extra upper position.
The parity conditions give rectangles and upper trapezoids. In
[Wong, Proposition 4.5 and its inverse construction](https://arxiv.org/pdf/2210.08684#page=12),
the contribution of any other balanced block to
$`-\rho(\mathfrak u)+2\rho(\mathfrak u\cap\mathfrak p)`$ cancels.
An unmatched upper position below $`b`$ contributes $`-1/2`$ on the
upper row and $`1/2`$ on the lower row. One above contributes the
opposite signs. Thus if $`s(b)`$ counts unmatched positions below minus
those above, the two entries are $`(b-s(b))/2`$ and $`(b+s(b))/2`$.
The zero residual hypothesis gives $`\delta_j=d-1-2j`$ for $`0\leq j<d`$,
so the residual compact weight is zero.

There are no parallelograms. The count of tempered factors in
[Wong–Zhang, §2.1](https://arxiv.org/pdf/2401.15660v3#page=5) is one,
including multiplicities. The preceding row computation identifies the
lowest type. Conversely, by the bijection of Proposition 4.5 that
lowest type recovers the same compact datum. Apply
[Wong, Algorithm 2.3](https://arxiv.org/pdf/2210.08684#page=4)
and [Wong–Zhang, §2.2](https://arxiv.org/pdf/2401.15660v3#page=7).
The split exponents are real for real infinitesimal character and can
be made nonnegative by the paired sign changes. A pair contributes
$`\gamma_i/2+\nu_i,\gamma_i/2-\nu_i`$ to the infinitesimal character.
Equality of multisets of pairs permits relabelling, including at a
repeated value. The imaginary roots are the roots of the residual compact
factor, whose parameter is its strictly dominant half-sum. Thus the
parameter is weak in the sense of [Adams–van Leeuwen–Trapa–Vogan,
Definition 6.3](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=33).
The induction is independent of the choice of parabolic
within the weakly dominant orders by [Adams–van Leeuwen–Trapa–Vogan,
Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51).
Lemma 6 now applies to **each** flag. The unique constituent containing
the distinguished lowest type gives the implication in entry 8.
In entry 16 only occurrence as a subquotient is required. For the
passage from cohomological to real induction see also
[Salamanca-Riba–Vogan, Propositions 4.1–4.2 and Theorem 4.3](https://math.mit.edu/~dav/unitAMrev.pdf#page=22),
which transports the split character unchanged.

### Quotients on chamber walls

**Lemma 7 (entry 9, including the walls).** Suppose the zero-parameter
flag is irreducible with lowest type $`\tau`$. In a weakly decreasing
order of nonnegative exponents every simple quotient of the flag
contains $`\tau`$.

**Proof.** Group equal strictly positive exponents into groups of sizes
$`m_1,\ldots,m_k`$ with respective values $`t_1>\cdots>t_k>0`$.
Absorb the $`z`$ zero exponents in the residual unitary factor. The
coarser real Levi is

$$
 \prod_{j=1}^k\mathrm{GL}_{m_j}(\mathbb C)\times U(p-n+z,z).
$$

Use [induction in stages, Vogan, Proposition 4.1.18](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=82).
First set **all** radial parameters to zero and perform the inner
induction to this Levi, obtaining $`W`$. This is unitary tempered
induction from unitary characters and a compact residual representation.
It is irreducible. Indeed, any proper nonzero submodule and its nonzero
quotient would both induce nontrivially, contrary to the hypothesis.
Exactness and preservation of nonzero modules follow in the compact
picture from compact semisimplicity and Peter–Weyl.

Restoring the positive exponents merely twists $`W`$ by
$`\prod_j|\det_{\mathbb C}|^{2t_j}`$ on the general linear factors.
The resulting outer parameter is strictly positive on every root of
the outer radical. Apply the [Langlands quotient theorem, Sakellaridis, Definition 10.5.1 and Theorem 10.5.2](https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=140).
The regrouping is also explained in
[Adams–van Leeuwen–Trapa–Vogan, p. 63](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=63).
Since all the restored twists restrict trivially to the compact
Levi, the compact restriction is unchanged. Hence $`\tau`$ is still a
lowest type, and it survives in the unique irreducible quotient by
[Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=35)
applied to the Langlands standard module just obtained. Indeed by
[Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51)
the original weak standard module is a direct sum of standard modules
with distinct simple quotients. Uniqueness of the quotient leaves
exactly one summand. Here the residual compact factor
has parameter equal to its half-sum, as required for a weak parameter.
If $`k=0`$ the conclusion is the original irreducibility hypothesis.
This avoids inferring admissibility on the original Cartan subgroup
from irreducibility at zero. $`\square`$

## Intertwining integrals

**Entry 10.** Use the compact picture of Lemma 6 with probability Haar
measure. In the formulation involving a compact group of separating
points, its image is the entire compact real form. Indeed the image is
closed and Zariski dense. A proper closed subgroup would admit a
nonconstant continuous function on its coset space. By Peter–Weyl,
averaging a sufficiently close finite sum of matrix coefficients over
the subgroup would give a nonconstant invariant matrix coefficient.
These coefficients extend algebraically to the complexification by
Lemma 1, contradicting density. Thus Haar probability pushes forward
to Haar probability. The integral is positive definite because the
functions are continuous and Haar measure has full support. The
opposite-parameter pairing follows by change of variables on the compact
quotient. The two half-moduli give the Jacobian and the opposite real
characters cancel. On complex compact points the identity follows by
continuation from the real form, with compact conjugation on the first
argument. The parameter in the [order datum](../../../lean/Upq/OppositionWord.lean#L17)
fixes the initial action. Taking the same compact realization for all
signed orders gives all subsequent actions on that space.

### The two-axis integral

**Lemma 8 (one scalar for every string).** Let $`m=|\gamma_i-\gamma_j|`$
be the absolute angular difference and let $`t\ge0`$ be the difference of the two ordered radial parameters.
For the two-axis integral with Haar factor $`\pi`$ omitted, the common
normalization $`z+m/2`$ at $`z>0`$ gives the limits

$$
 u_l=\prod_{j=1}^l\frac{t-m/2-j}{t+m/2+j},\qquad l\geq0.
$$

**Proof.** Work with axes fixed, integrating over the opposite
unipotent subgroup. For $`w\in\mathbb C`$ the lower unipotent with
off-diagonal entry $`w`$ is an upper triangular matrix times

$$
 (1+|w|^2)^{-1/2}
 \begin{pmatrix}1&-\bar w\\ w&1\end{pmatrix}.
$$

The positive diagonal entries of the triangular factor are
$`(1+|w|^2)^{-1/2},(1+|w|^2)^{1/2}`$. Their normalized character
is $`(1+|w|^2)^{-1-z}`$ on this rank-one factor.
In the symmetric power of degree $`m+2l`$ the weight monomial has
exponents $`m+l,l`$ in one order or the other. Its diagonal coefficient
is

$$
 (1+|w|^2)^{-m/2-l}
 \sum_{a=0}^l(-1)^a\binom{l}{a}\binom{m+l}{a}|w|^{2a}.
$$

Indeed one must select the same number of off-diagonal entries from
both factors. This explains why interchanging the labels preserves
the answer. The radial substitution $`v=|w|^2`$ gives the beta integral
in [Garrett, §2](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf#page=4)
in the fixed-axis convention. In the notation of
[the finite sum](../../../lean/Upq/FlagIntertwiners.lean#L27),
$`I_0(z)=1/(z+m/2)`$. The [gamma recurrence](../../../lean/Upq/FlagIntertwiners.lean#L42)
and [finite product](../../../lean/Upq/ExchangeIntegral.lean#L42) give
$`(z+m/2)I_l(z)=\prod_{j=1}^l(z-m/2-j)/(z+m/2+j)`$.
All the denominators stay positive at $`t`$. Take
$`z_k=t+1/(k+1)`$ and $`c_k=z_k+m/2`$. This proves the simultaneous
limit with $`u_0=1`$, even for $`m=t=0`$. The sign $`(-1)^l`$ at
$`t=0`$ reflects the use of fixed axes.

To see that the index agrees with the [specified string](../../../lean/Upq/WeightSpectrum.lean#L11),
apply the raising matrix unit in the direction of the larger weight,
then its adjoint. The monomial gives the eigenvalue $`l(m+l+1)`$,
strictly increasing with $`l`$ by [the level formula](../../../lean/Upq/Exchange.lean#L22).
For an upper-invariant image the upper unitary part acts trivially.
Evaluation of a represented vector is $`v\mapsto\langle x,v\rangle`$.
Orthogonal projection to each two-axis summand preserves the weight
and the eigenvalue of $`x`$. Angular integration eliminates all
off-diagonal weights, and the diagonal coefficient computed above
multiplies this functional by $`u_l`$ on every summand.

On each finite compact type the restricted action has a finite
decomposition into these rank-one types. The paired circle weight
in each string is one-dimensional and the integral acts on that line
by this same scalar in every copy. Thus the normalized limit acts on
the compact-finite vectors. Intertwining passes to the limit there,
since the action of any fixed Lie algebra element is affine in the
induction parameter by Lemma 6 and takes a fixed finite collection of
types into another finite collection. For the regular intertwining
identity see [Knapp–Stein, Theorem 6.6 and Proposition 7.1](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=30).
Induction in stages gives the operator on the whole flag. $`\square`$

### The last-axis integral

For $`U(d+1,1)`$ put $`h=d+1`$ and use the null cone
in $`\mathbb C^h\oplus\mathbb C`$. On its section with last coordinate
one, the compact components are the harmonic polynomials of bidegree
$`(k,l)`$. For $`h=1`$ only $`kl=0`$ occurs, since the complex Laplacian
kills a monomial precisely in those degrees. In the convention with
total homogeneity $`-h-2t`$ and angular difference $`b`$, the two
homogeneities are $`\alpha=(b-h)/2-t`$ and $`\beta=(-b-h)/2-t`$.
Interchanging the holomorphic and antiholomorphic variables interchanges
$`b`$, $`-b`$ and the two indices. Factoring out the harmonic polynomial
leaves powers $`\alpha-k,\beta-l`$ of the last coordinate and its
conjugate. The two noncompact raising components have coefficients
$`k-\alpha,l-\beta`$ after projection to the next harmonic degree.
Indeed differentiation of those powers gives the two coefficients
up to the common sign of the infinitesimal action, and differentiation
of the polynomial itself lowers degree. See
[Howe–Tan, §4, Lemma 4.1](https://arxiv.org/pdf/math/9301214#page=37).
Choose the nonzero leading Laurent coefficient of the rank-one
intertwining family on the compact-finite space at $`t`$.
Meromorphic continuation with a common local denominator is used here,
as in [Knapp–Stein, Theorem 4.2](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf).
Compact multiplicity one makes this operator scalar on each bidegree.
Projecting the two actions to a nonzero raising component gives
exactly the transitions at $`t`$ and $`-t`$ of
[the harmonic assertion](../../../lean/Upq/HarmonicTransition.lean#L25).
Upper invariance selects the constant harmonic in every fiber. No
general nonvanishing on that particular harmonic is required.

**Exchange of adjacent flags.** The proof of [`Upq.External.adjacentFlags`](../../../lean/Upq/AdjacentFlags.lean#L77) uses a single operator in the common compact picture, with the existence of the flag supplied by entry 5 and the common realization by entry 10.

## Normalization and the three ranges

**Convention for entries 11–21.** Let $`\mathfrak q=\mathfrak l+\mathfrak u`$
be the block upper triangular parabolic and put $`K_L=K\cap L`$,
$`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$.
Write $`\mathcal R^j_{\mathfrak q}Z`$ for normalized right induction.
Inflate $`Z`$ trivially on the radical, tensor with
$`\det\mathfrak u`$, coinduce from $`\mathfrak q`$ with the $`K_L`$-finite
condition and take the $`j`$th right derived Zuckerman functor.
These are [the operations used here](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L215).
In matrix coordinates the compact subgroup is the block diagonal product
on the two rows. Its representation category is identified by Lemma 2.
Evaluation at the identity identifies the right adjoint to restriction
with finite coinduction by the enveloping algebra adjunction. The right
adjoint that restores $`K`$ is identified in the same way, by its
adjunction. An equivalence preserving these functors preserves their
derived functors, since it and its inverse are exact and preserve
injectives. For an arbitrary
[parabolic in these coordinates](../../../lean/Upq/Aq/Induction.lean#L56), surjectivity
and the prescribed kernel give the coordinate ring of precisely the
block diagonal subgroup. The projection on the Lie algebra removes all
off-block entries. Hence the same argument applies to every such choice.
See [Vogan, Lemma 6.1.22 and (6.1.23)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=168)
and [§6.2](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=178).

**Lemma 9 (the character shift).** Suppose block $`i`$ has size $`n_i`$
and let $`a_i,d_i`$ be the sums of the sizes before and after it.
The shift of its infinitesimal character under normalized induction is
constant on the block, of value $`(d_i-a_i)/2`$.

**Proof.** In the nilradical each index in this block occurs positively
$`d_i`$ times and negatively $`a_i`$ times. The determinant therefore adds
$`d_i-a_i`$. The half-sum for the ambient order with the blocks reversed
is $`\rho_{\mathfrak l}-\rho(\mathfrak u)`$, where
$`\rho_{\mathfrak l}`$ is the half-sum within the blocks and
$`\rho(\mathfrak u)`$ is the half-sum of radical roots. This leaves
$`\rho(\mathfrak u)`$ in addition to the ordinary Levi character, as in
[Knapp–Vogan, Proposition 0.48](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31).
$`\square`$

**Entry 11.** The restriction of $`\rho_{\mathfrak l}`$ to the Levi
center vanishes. For an integral determinant line with differential
$`\lambda`$ the [weakly fair test](../../../lean/Upq/Aq/WeaklyFair.lean#L61)
is therefore exactly the test on $`\lambda+\rho(\mathfrak u)`$ in
[Knapp–Vogan, Definition 0.52](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33).
The line is unitary since the determinants have modulus one. Apply
[Theorem 0.54](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=34)
and transport the invariant positive form through the middle-degree
isomorphism of Theorem 0.53(b). Differentiating invariance for
$`\mathfrak u(p,q)`$ and extending sesquilinearly gives adjoint
$`X\mapsto JX^*J`$. On the zero module positivity is vacuous.

**Entry 12.** The equivalent [ordering test](../../../lean/Upq/Aq/Transitivity.lean#L66)
is [Trapa, Definition 3.4 and Lemma 3.5(c)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=6).
Apply [Theorem 3.1(b)(i),(iv)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5).
Here one must transfer vanishing in **each** degree from left induction
$`\mathcal L_j`$ to right induction. Write $`h`$ for the compact-finite
Hermitian dual. For the unitary line $`Z`$, $`Z^h\simeq Z`$ and

$$
 \mathcal R^j Z \simeq \mathcal R^j(Z^h)\simeq(\mathcal L_j Z)^h
 \qquad(0\le j\le 2S)
$$

by [Knapp–Vogan, Proposition 0.43(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=25)
and [Theorems 0.44(b) and 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26).
The finite-length Harish–Chandra modules are admissible, so double Hermitian duality
recovers the original module on each compact type and preserves simplicity.
The relative complex ends at $`\dim(\mathfrak k/\mathfrak k_L)=2S`$.
This gives concentration and simplicity when the middle degree is nonzero.

**Entry 13.** Consider the [functional on the Levi enveloping algebra](../../../lean/Upq/Aq/MiddleGood.lean#L25).
Order a Poincaré–Birkhoff–Witt basis with negative root vectors first,
then diagonal elements, then positive root vectors in the specified
within-block orders. Every central element has weight zero. Every
monomial of weight zero containing any root vector begins with a
negative root vector, so its value under the functional is zero. On a
diagonal monomial the successive left eigenvalue identities and the
value one at the identity give evaluation at the prescribed weight.
Consequently its restriction to the center is precisely the
Harish–Chandra projection evaluated at that weight. This argument does
not require a highest vector in the inducing representation. By Lemma 9,
the shifted entries are $`f_i+(1-p-q)/2`$. Thus the strict inequalities
test every root of $`\mathfrak u`$. Apply [Knapp–Vogan, Definition 0.49,
Theorems 0.50(a),(b),(c′) and 0.51(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31).
Part (b) transfers the unitarity assertion to the right functor.

**Entry 14.** For the [specified refinement](../../../lean/Upq/Aq/Transitivity.lean#L20)
the quotient of the fine radical by the outer radical is the inner
radical. Taking top exterior powers gives the tensor product of the two
determinants. Compact degrees add by the same root decomposition. The
unchanged factors have identity induction in degree zero. By
[Vogan, Proposition 6.3.6](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187)
the terms in bidegree $`(a,b)`$ of the second page are outer induction
in degree $`a`$ of inner induction in degree $`b`$. The hypothesis
leaves only the row $`b=S_{\rm inner}`$. No differential survives,
and total degree $`S_{\rm outer}+S_{\rm inner}`$ has just one filtration
quotient. This proves the asserted isomorphism without a range
hypothesis on the outer parabolic.

## The block labels

**Definitions for entries 15–18.** Write $`N=p+q`$. A datum $`D`$ for
$`U(p,q)`$ is a multiset of blocks with distinct contents, ordered when
needed by decreasing content. In the
[ordered FPP datum](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockData.lean#L137)
the numerical indices increase with content, so the reading order
in each compact row is from larger indices to smaller ones. A block has two row sizes $`(r,s)`$,
$`r+s>0`$, a content $`c\in\tfrac12\mathbb Z`$, a shape, and a decreasing
list in the weak sense of $`\min(r,s)`$ real exponents $`t\ge0`$.
The row totals are $`p,q`$. If $`r=s`$ the shape is a rectangle when
$`2c+N`$ is even and a parallelogram with one of two orientations when
it is odd. If $`|r-s|=1`$ the shape is a trapezoid and $`2c+N`$ must be
odd. These are all possibilities. Each exponent contributes the two
coordinates $`c+t,c-t`$, and an unmatched position contributes $`c`$.

The assertion that $`D`$ [labels](../../../lean/Upq/Aq/Parameters.lean#L27) a module
$`X`$ requires validity and **both** of the following properties.

1. The prescribed compact type is a lowest type of $`X`$. Its weight
   is obtained from the block contents by subtracting
   $`\rho(\mathfrak u)`$, adding the orientation correction and adding
   $`2\rho(\mathfrak u\cap\mathfrak p)`$. The correction is zero except
   on a parallelogram, where it is $`1/2`$ on one row and $`-1/2`$ on
   the other, with positive orientation meaning
   $`+1/2`$ in the upper row.
2. The module $`X`$ is a subquotient of middle-degree right induction
   from the prescribed block principal series. This is the [subquotient
   condition](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L235).

**Entries 15–16.** Start with a lowest type of the given irreducible
module. [Wong, Algorithm 2.3](https://arxiv.org/pdf/2210.08684#page=4) and
[Proposition 4.5](https://arxiv.org/pdf/2210.08684#page=12)
give the compact datum and its inverse. In applying the Hermitian
formulation of Definition 4.7 one can check the hypothesis directly.
On each hyperbolic pair the diagonal unitary matrix with entries
$`1,-1`$ interchanges the isotropic lines. Their product, extended by
the identity, fixes the compact Cartan part and reverses the split
part. It therefore fixes the compact parameter and negates the real
continuous parameter. Apply [Wong, Theorem 2.4](https://arxiv.org/pdf/2210.08684#page=4).
For the classification without a separate Hermitian hypothesis see
also the last sentence before [Wong–Zhang, Example 2.6](https://arxiv.org/pdf/2401.15660v3#page=7).

In [§2.2, Definition 2.5 and Method I](https://arxiv.org/pdf/2401.15660v3#page=6),
write $`c'=c-\rho(\mathfrak u)_i`$ on block $`i`$.
On a split pair use angular weight $`2c'`$ and radial exponent $`t`$,
and use weight $`c'`$ on an unmatched position. The half-modulus in
Lemma 6 is now taken inside the block. This gives the [differential
and compact character](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L185).
Indeed $`2c'`$ is integral, and on a trapezoid $`2c'`$ is even
because both $`2c`$ and $`d_i-a_i`$ have parity $`N-1`$.
For each pair of unit vectors $`u,v`$ of opposite signature use
$`(u+v)/\sqrt2,(u-v)/\sqrt2`$ in opposite positions in the block.
The remaining unit vector, when present, occupies the center.
This gives the required [Gram matrix](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L42).
Any two such ordered orthonormal bases with the same Gram matrix differ
by a block unitary map preserving both forms, hence by the compact Levi.
The coinduction and compact adjunctions express the normalized principal
series. Indeed evaluation at the identity first gives maps into the
inducing line for the flag parabolic. Conversely a covariant functional
$`e`$ gives $`v\mapsto(k\mapsto e(kv))`$ as in Lemma 6. The same proof
works with the two rows exchanged and a residual character. Thus the
two adjunctions represent the same functor of the source module.
Lemma 9 restores $`c`$ from $`c'`$, which proves the coordinate assertion
simultaneously with the subquotient assertion.

The paragraph before Example 2.6 specifies uniqueness of the factor
with the given lowest type in **both** constructions. The character on
a complex factor of Method II is $`(z/|z|)^{2c}|z|^{2t}`$.
[Salamanca-Riba–Vogan, Propositions 4.1–4.2 and Theorem 4.3](https://math.mit.edu/~dav/unitAMrev.pdf#page=23)
give the passage to real induction with the same split character.
For the residual compact factor and arbitrary flags in entry 16 see
[the calculation for entries 7–8](#the-ordinary-principal-series).

### Orientation and the two multisets

**Lemma 10 (entry 17).** Let $`D,E`$ label simple Harish–Chandra
modules $`X,V`$ of the same group. Let $`P(D)`$ record each pair
$`(2c,t)`$ with $`t>0`$, counted with multiplicity. Let $`T(D)`$ delete
one place in each row for each recorded pair, retain the other entries
with their shapes, orientations and zero exponents, and omit empty blocks.
These are [the two multisets](../../../lean/Upq/Aq/RestoreLabels.lean#L21)
called `positive` and `tempered`. Then

$$
 X\simeq V\quad\Longleftrightarrow\quad
 P(D)=P(E)\ \text{and}\ T(D)=T(E).
$$

**Proof.** The required equivalence of combinatorial data is stated at
the [end of Wong, Example 4.9, p. 14, immediately before Definition 4.10](https://arxiv.org/pdf/2210.08684#page=14).
The allowed changes are independent reversals of parallelograms all
of whose exponents are nonzero. Such a change preserves $`P`$ and
the block disappears from $`T`$.

Conversely, fix a content occurring in either multiset. Its positive
list is recovered by sorting the corresponding pairs in $`P`$.
Let $`k`$ be their number. When the content occurs in $`T`$, add
$`k`$ to both residual row sizes and retain exactly its indicated shape
and orientation. Fill the remaining paired positions with zeros.
Distinctness of contents makes the reconstruction unique. When the
content is absent from $`T`$, the original sizes must be $`(k,k)`$.
Parity of $`2c+N`$ distinguishes the two possible shapes. Only a
parallelogram leaves an orientation unspecified, and all its exponents
are positive. Wong's rule identifies exactly those choices.
This proves both implications. $`\square`$

For instance, in $`U(2,2)`$ a single parallelogram of content $`1/2`$
with list $`(2,0)`$ leaves a parallelogram of size $`(1,1)`$.
With list $`(2,1)`$ the residual datum is empty. Thus even one zero
changes whether the orientation is remembered.

### Restoring the three parts

**Lemma 11 (entry 18).** Let $`N,m>0`$ and let $`X`$ be a simple Harish–Chandra module with labels $`D`$
and coordinates $`x+(1-N)/2`$ for $`x`$ in an integral multiset $`L`$.
Suppose $`M>0`$ is integral and $`-M<x<M+N-1`$ for all $`x\in L`$.
Take the ordered Levi $`U(0,m)\times U(p,q)\times U(0,m)`$ in
$`U(p,q+2m)`$ and put

$$
 Z=\det^M\boxtimes X\boxtimes\det^{-M},\qquad
 Y=\mathcal R^S_{\rm outer} Z.
$$

Under the [validity, ordering and irreducibility hypotheses](../../../lean/Upq/Aq/Recovery.lean#L25),
$`Y`$ itself has the restored labels.

**Proof.** The three shifts of doubled contents are
$`N+m,0,-(N+m)`$ by Lemma 9. The smallest shifted entry on the first
factor is $`M+(N+1)/2`$ and the largest on the last factor is
$`-M-(N+1)/2`$, using the extremes of $`\rho_m`$.
Every middle entry lies strictly between $`-M-(N-1)/2`$ and
$`M+(N-1)/2`$. Thus the entire outer parameter is in the strict good
range. [Knapp–Vogan, Theorems 0.46 and 0.50(a),(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31)
give finite length, concentration, and the middle left–right
isomorphism. The long exact sequence therefore makes the outer
middle functor exact on finite-length modules whose simple factors
have this infinitesimal character. Indeed extensions of concentrated
modules are concentrated by exactness in each other degree.

To check the subquotient condition, refine the three parts by the
individual blocks. The half-sum of the fine radical is the sum of
the outer and inner half-sums. Restoring the outer shift and then
subtracting the fine half-sum gives the original shifted contents for
the inner principal series, with all split exponents unchanged.
Inside the three parts take the product of the three Method I series.
The inner middle cohomology contains $`Z`$ as a subquotient, by the
three label hypotheses and the Künneth formula for the product of the
three relative complexes over $`\mathbb C`$. All inner degrees have
finite length and their constituents have the same Levi infinitesimal
character, by [Knapp–Vogan, Theorem 0.46(b) and Proposition 0.48](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26).
Thus the spectral sequence of [Vogan, Proposition 6.3.6](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187)
has only the **outer column** $`a=S`$. In total middle degree it
identifies the fine induction with outer middle induction of the
inner middle cohomology. Exactness now gives $`Y`$ as a subquotient.
No inner concentration was assumed.

For the lowest type, making the compact parameter constant on each of
the three parts preserves the strict order between them. This is the
singularization of [Salamanca-Riba–Vogan, (2.3a)–(2.3h), Proposition 2.12
and Theorem 2.13(a),(b)](https://math.mit.edu/~dav/unitAMrev.pdf#page=17).
By the [bottom layer map, Proposition 2.8 and Theorem 2.9](https://math.mit.edu/~dav/unitAMrev.pdf#page=15),
the compact induction of the specified lowest type of $`Z`$ occurs in
left induction. Its weight adds $`2\rho(\mathfrak u_{\rm outer}\cap\mathfrak p)`$
to the inner weight. This is precisely the restored prescription,
since the added outer content cancels the outer summand in the
subtracted half-sum. All inner orientations remain as chosen.
Theorem 2.13(b) places this type in the distinguished irreducible
subquotient as a lowest type. The middle left–right isomorphism and
irreducibility identify that subquotient with $`Y`$. Taking $`Y`$
itself gives the requested simple subquotient. $`\square`$

## Euler classes and finite characters

Write $`[A]`$ for the class of a finite-length module in the free
abelian group on simple isomorphism classes, with composition
multiplicities. Write $`K_L=K\cap L`$, $`U_c=\mathfrak u\cap\mathfrak k`$
and $`U_n=\mathfrak u\cap\mathfrak p`$. In entries 19–21 use the single
convention

$$
 \mathcal E_{\mathfrak q}(Z)=
 \sum_{j=0}^{2S}(-1)^{j+S}[\mathcal R^j_{\mathfrak q} Z].
$$

The bound follows from the relative complex. Finite length follows
from [Knapp–Vogan, Theorem 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26).

**Lemma 12 (entry 19).** For a finite simple compact test $`F`$ the
multiplicity of $`F`$ in $`\mathcal E_{\mathfrak q}(Z)`$ equals

$$
 \left\langle
 F|_{K_L}\otimes\sum_i(-1)^i\bigwedge^i U_c^*,\
 Z|_{K_L}\otimes\det U_n\otimes\mathrm{Sym} U_n
 \right\rangle_{K_L},
$$

where the bracket denotes the additive extension of the dimension of the
space of compact intertwiners from the first argument to the second.

**Proof.** Use the last equality of [Vogan, Theorem 6.3.12](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190).
Replace alternating compact nilradical cohomology by its cochains.
This puts the dual exterior factor on the test and the noncompact
determinant on the coefficient. The signs agree since
$`(-1)^{S-j}=(-1)^{S+j}`$. Concentration gives the ordinary
multiplicity in degree $`S`$.

For the [specified rectangles](../../../lean/Upq/Aq/CompactEuler.lean#L437),
a mixed matrix space from a later row $`B`$ to an earlier row $`A`$
is $`A\otimes B^*`$. The [Cauchy identity, Macdonald, I, §4, (4.3)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf)
gives one summand $`S_\lambda A\otimes S_\lambda B^*`$ for each
partition of length at most the smaller dimension. A zero dimension
allows just the empty partition. The determinant contributes the
dimension of $`B`$ on $`A`$ and minus the dimension of $`A`$ on $`B`$.
The signed compact test is finite. For each simple summand of the test,
on a row outside the distinguished block only a determinant and at most
one Schur factor can occur. Removing the determinant and undoing
duality if necessary recovers that partition uniquely. Each rectangle
has such an endpoint. Thus only finitely many tuples contribute,
including when $`Z`$ is infinite-dimensional. Move the remaining Schur
factors to the test by duality, then decompose the resulting finite
test against the distinguished module by compact multiplicities. This
is exactly the [contraction](../../../lean/Upq/Aq/CompactEuler.lean#L199) and
[finite sum](../../../lean/Upq/Aq/CompactEuler.lean#L354). $`\square`$

The two specializations of the compact pairing are proved. For [two consecutive columns](../../../lean/Upq/Aq/SignedEuler.lean#L377) the compact factors of the rectangles are disjoint. Lean derives both row formulas and counts their solutions as pairs of partitions. For the [lower enlargement](../../../lean/Upq/Aq/FramePairing.lean) the two rectangles share the middle upper factor. The determinant weights give $`M+p`$ and $`-M-p`$ on the outer factors and zero on the middle factor. The proof identifies the dual Schur factors on the middle block, recovers the unique partitions from the exterior labels and treats zero contributions as well.

The proof gives the [compact alternation (115)](../../../lean/Upq/Aq/Blattner.lean), its [two-block specialization](../../../lean/Upq/Aq/SignedEuler.lean), the [middle tensor multiplicities](../../../lean/Upq/Aq/MatrixEuler.lean) and [Lemma 30.1](../../../lean/Upq/Aq/StableMultiplicity.lean). For §23 it carries out [central projection](../../../lean/Upq/Aq/ExteriorTensor.lean), [translation](../../../lean/Upq/Aq/Translation.lean), [the circle calculation](../../../lean/Upq/Aq/RadialTrace.lean), [Weyl cancellation](../../../lean/Upq/Aq/WeylRefinement.lean), the [signed matching identity](../../../lean/Upq/Aq/CompactFormula.lean) and the [least-list criterion](../../../lean/Upq/Aq/CharacterCriterion.lean).

### The inducing character

**Construction for entry 20.** The ordered block sizes and signatures
are the multiplicities in the [two multisets of block indices](../../../lean/Upq/Aq/Arrays.lean#L67).
For a regular arrangement, meaning that entries within each block
are distinct, order its integral entries $`x_{ij}`$ strictly decreasingly
within each block, with $`0\le j<n_i`$. Use the finite-dimensional
Levi module $`Z_x`$ of highest weight

$$
 \lambda_{ij}=x_{ij}-(d_i+n_i-1-j).
$$

Here $`d_i`$ is as in Lemma 9. Consecutive differences are nonnegative
integers. By Lemma 9 the shifted coordinates are

$$
 \lambda_{ij}+\frac{n_i-1-2j}{2}+\frac{d_i-a_i}{2}
 =x_{ij}+\frac{1-N}{2}.
$$

For an initial consecutive string of bottom $`b_i`$ this gives the
constant $`b_i-d_i`$, exactly [the determinant exponent](../../../lean/Upq/Aq/Column.lean#L70).
Assign $`V(x)=\mathcal E_{\mathfrak q}(Z_x)`$ to the corresponding
regular arrangement. Changes of layout permute coordinates in the
two compact rows, hence give conjugate parabolics and isomorphic
inductions. On arguments outside the stated conditions take zero.
This specifies both the line and the infinitesimal support of the
[Euler operation](../../../lean/Upq/Aq/LeviTensor.lean#L384).

For a given order within the Levi, let $`e^\eta`$ denote a monomial
of weight $`\eta`$ and set $`\delta_{ij}=d_i+n_i-1-j`$.
For finite-dimensional coefficients define

$$
 C(Z)=e^\delta\mathrm{ch}(Z)\prod_{\alpha>0\ {\rm in}\ \mathfrak l}
 (1-e^{-\alpha}),\qquad
 D(W)=\mathrm{ch}(W^*|_L).
$$

On infinite-dimensional arguments of these auxiliary functions take
zero. The [Weyl character formula](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=141)
identifies $`C(Z_x)`$ with the within-block alternant of $`x`$.
Map each strictly dominant monomial to the assigned class and every
other monomial to zero, extending additively. Each regular alternant
in the chosen chamber has exactly one such monomial with coefficient
one. Complete reducibility on restriction to the compact form of
each general linear factor and integrality of the diagonal weights
give the required value on every finite-dimensional Levi module.

For the [filtration](../../../lean/Upq/Aq/LeviTensor.lean#L256) let the diagonal
grading element have value $`-i`$ on block $`i`$. Filter $`W^*`$
by sums of eigenspaces of grades at least $`a`$. The Levi preserves
the grading and the radical raises it strictly. The successive quotients
therefore have trivial radical action. Tensor with $`Z\otimes\det\mathfrak u`$
and apply exact coinduction, using [Vogan, Lemma 6.1.22](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=168) and [Lemmas 7.2.2 and 7.2.3](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=230).
The quotients are normalized coinductions of the tensor products of
$`Z`$ with the graded pieces. Their numerators sum to $`C(Z)D(W)`$.
For the [long exact sequence](../../../lean/Upq/Aq/LeviTensor.lean#L272) take
the actual images of the connecting maps. If the middle and quotient
cohomologies have finite length and vanish above $`n`$, each submodule
cohomology is an extension of a submodule of the middle cohomology
by a quotient of the preceding quotient cohomology. This proves finite
length and the bound $`n+1`$ for the submodule, including the zero
incoming image at degree zero. In the notation of entry 20, exactness
gives $`B_j+C_j=A_j+D_j+D_{j+1}`$ and $`D_0=D_{n+2}=0`$. The [additivity argument](admissions.md#20-the-euler-operation-on-the-inducing-side)
then gives [Vogan, Lemma 7.2.9](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=234).
Take the exterior action on composition factors, choosing $`W`$ dual
to the desired exterior power because the formula uses $`W^*`$. This
makes all these choices simultaneously.

### The compact formula

**Entry 21.** Use this very $`V`$ in Lemma 12. Sort the given entries
within each block, taking upper positions before lower ones. The
sorting permutation and the multiset of torus weights of $`Z_x`$
satisfy [the Levi identity](../../../lean/Upq/Aq/WeylRefinement.lean#L51) by
the formula for $`C(Z_x)`$ after multiplication by $`e^{-\delta}`$.
Neither depends on the compact test. Inverting the upper torus variables
in the Weyl formula gives [the dual identity](../../../lean/Upq/Aq/EulerTrace.lean#L131)
with the upper shift $`(p-1,\ldots,0)`$. By [Weyl integration, Conrad–Landesman,
Theorem 15.3](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=66),
the constant term of the compact integrand is the multiplicity times
$`\prod_i r_i!s_i!`$, the order of the compact Levi Weyl group.
For each mixed root $`\alpha`$ the determinant and symmetric factor
give $`\sum_{k\ge1} e^{k\alpha}`$. Its grade is positive in every
term. After fixing the test, take the largest absolute grade among all
terms of the finite remaining product, adjoining zero. Each individual
exponent contributing to weight zero is bounded by that integer.
Thus the [finite pairing](../../../lean/Upq/Aq/EulerTrace.lean#L614) stabilizes.
Every extractor prescribed on the monomials agrees on these finite
sums by linearity, as required by [the quantifiers](../../../lean/Upq/Aq/EulerTrace.lean#L642).

### The real formula

**Entry 22.** For $`p=q+h`$ the two isotropic slots of each pair and the
residual slots have [parameters](../../../lean/Upq/Aq/PrincipalTensor.lean#L41)

$$
 \gamma_i=x_i^++x_i^-+1-p-q,\qquad
 \nu_i=(x_i^+-x_i^-)/2,\qquad
 \lambda_j=x_j^0-(p-1-j)\quad(0\le j<h).
$$

For dominant residual weight take the actual normalized real induction
in the specified order. For all other arguments one can take zero.
The two characters on a pair contribute $`\gamma_i/2\pm\nu_i`$ and
the residual entry contributes $`\lambda_j+(h-1-2j)/2`$.
These are the original slots shifted by $`(1-p-q)/2`$, by
[Vogan, Lemma 4.1.16](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=82).
For trivial residual weight Lemma 6 gives the composition factors
for every flag. In general compact reciprocity maps a nonzero compact
embedding to a nonzero covariant map by evaluation.

Define the additive map on monomials as above, imposing strict dominance
only on the residual slots. The [tensor identity and filtration,
Vogan, Lemma 4.5.2(a)–(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=112)
multiply residual numerators by the character of the exterior power
on all slots. The paired lines are separate one-dimensional factors and
the residual character follows from the exterior Pieri rule of Lemma 1.
Finally, [the exterior operation](../../../lean/Upq/Aq/ExteriorTensor.lean#L80) is
quantified universally here. Its value on every simple class for either
specified sign is forced by the actual tensor product. The Lie algebra
isomorphism is a compact intertwiner by [connectedness](../../../lean/Upq/Connected.lean#L58),
and Jordan–Hölder makes the sum of its composition factors unique.
Additivity forces the same operation on the whole group for those signs.
Thus the real identity applies to every allowed choice.
