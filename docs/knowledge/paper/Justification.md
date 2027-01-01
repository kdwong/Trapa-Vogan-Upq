# Deductions from the external theorems

Entry numbers refer to the [catalogue of assumptions](admissions.md).

| Entries | Argument |
| --- | --- |
| 1 | [The algebraic pair](#the-algebraic-pair) |
| 2 | [Oscillator representations and the integral](#oscillator-representations) |
| 3–4, 9 | [Ordinary principal series, including chamber walls](#the-ordinary-principal-series) |
| 3 | [Intertwining integrals](#intertwining-integrals) |
| 5–7 | [Normalization and the three ranges](#normalization-and-the-three-ranges) |
| 8–10 | [Block labels, orientations and separated induction](#the-block-labels) |
| 11–12 | [Euler classes and compact multiplicities](#euler-classes-and-finite-characters) |

## The algebraic pair

**Lemma 1.** For $`J=\mathrm{diag}(I_p,-I_q)`$, the group
$`G=\{g\in\mathrm{GL}_{p+q}(\mathbb C):g^*Jg=J\}`$ has maximal compact subgroup
$`K=U(p)\times U(q)`$ embedded block diagonally.

**Proof.** The unitary matrices in $`G`$ commute with $`J`$, so they form $`K`$.
If $`K\subseteq H\subseteq G`$ with $`H`$ a compact subgroup, then $`g^*=Jg^{-1}J\in H`$
for every $`g\in H`$. All integer powers of the positive definite matrix $`g^*g`$ lie in $`H`$ and are bounded, so its
eigenvalues are all one. Thus $`g^*g=I`$ and $`H=K`$. $`\square`$

**Lemma 2.** The complexification of $`K`$ is
$`\mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)`$, and its regular functions
are determined by their restrictions to $`K`$.

**Proof.** In each factor the matrix and its conjugate become independent
matrices $`A,B`$ subject to $`B^tA=I`$. Elimination of $`B`$ gives the coordinate
ring $`\mathbb C[A_{ij},\det(A)^{-1}]`$. The Lie algebra of the Zariski closure
of $`K`$ contains the complex span of $`\mathfrak u(p)\oplus\mathfrak u(q)`$,
which is the full Lie algebra. Connectedness gives the assertion.
See [Jablonski, Lemma 4.18](https://math.ou.edu/~mjablonski/math/Jablonski-Thesis_main-04-10-2008.pdf#page=61). $`\square`$

For [entry 1](admissions.md#the-algebraic-pair), take the real structure
$`X\mapsto-JX^*J`$ on $`\mathfrak{gl}_{p+q}(\mathbb C)`$. Block conjugation acts
on the off-diagonal blocks, for $`(A,B)\in\mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)`$, by $`T\mapsto ATB^{-1}`$ and $`U\mapsto BUA^{-1}`$.
The compact types are the tensor products of the two highest weight modules.
The trivial line suffices for the auxiliary assignment to block data in entry 1.
Entry 8 assigns block data to a given module by its lowest type and occurrence
in an induced series.

### Algebraic hypotheses

For all integers $`p,q\geq0`$ there exists an [algebraic Harish–Chandra pair](../../../lean/Upq/Statement.lean#L23)
for $`U(p,q)`$ in the ABPTV and FPP coordinates. Its Lie algebra is
$`\mathfrak{gl}_{p+q}(\mathbb C)`$ and its complexified compact group is
$`\mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)`$. The data include the
real coordinate Hopf algebra, block inclusions, involutions, a compact group of
real points separating regular functions, all simple compact types with their highest
weights and two rational actions on $`\mathbb C^{pq}`$. The [assignment to block data](../../../lean/vendor/FPP/ClassicalFPP/ExternalUnitarySignatures.lean#L27)
must give an irreducible Harish–Chandra module for each valid datum.

The block diagonal subgroup $`K=U(p)\times U(q)`$ is maximal compact
by [Kobayashi, §2.3, p. 22](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/18-Memoirs92.pdf#page=26) and [Knapp, Proposition 7.19(a), p. 448](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=466). [Lemmas 1–2](#the-algebraic-pair) also give its complexification and separation by real
points. The compact types follow from [Etingof, Theorem 25.17](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=138) and [§27.3](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=147). The off-diagonal blocks
give the two rational actions. The trivial module suffices for the
auxiliary assignment. [Entry 8](admissions.md#8-classification-of-irreducible-harish-chandra-modules-with-real-infinitesimal-character) relates the block data to a prescribed module.

## Oscillator representations

**Entry 2.** Write $`G=U(p,q)`$, $`K=U(p)\times U(q)`$, $`G'=U(r,s)`$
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
$`Q:B\to T`$ be the quotient and $`\pi=Q|_P`$. Then the dual of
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

### Simple quotients

See [Paul, Theorem 2.2(2), Lemma 2.5 and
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
the quotient map of Lemma 3. Only $`\ker Q\subseteq\mathrm{rad}H`$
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

### Oscillator hypotheses

Let $`(X,H_X)`$ be as in [entry 2](admissions.md#ordinary-theta-correspondence).
Write $`\rho_k=((k-1)/2,(k-3)/2,\ldots,(1-k)/2)`$, with $`\rho_0`$ empty.

Fix the source $`(X,H_X)`$ for $`U(p,q)`$ with $`p,q>0`$ and
integers $`a,b`$. Put $`d=\min(p,q)`$. There exist a locally finite measure
$`\mu`$ on $`\mathbb R^d`$ positive on every nonempty open set, an integer
$`N\geq0`$ and a single family of [realizations](../../../lean/Upq/Oscillator.lean#L19)
for all $`r,s\geq p+q`$ with $`r-s=a-b`$.

At each rank the data are a [graded compact module](../../../lean/Upq/FockDegrees.lean#L15)
$`P`$ with a sesquilinear form $`m`$, a module $`T`$ for $`U(r,s)`$, a linear
map $`\pi:P\to T`$ and real functions $`C(x,y;\cdot)`$ on $`\mathbb R^d`$
for $`x,y\in P`$. For a compact weight $`\eta`$ let $`P_\eta^0`$ denote the
[highest weight space](../../../lean/Upq/FockDegrees.lean#L33) of weight $`\eta`$ in
degree $`\sum_i|\eta_i-v_i|`$, where $`v=(0^r,(q-p)^s)`$ is the vacuum weight.

1. **Orthogonal decomposition.** Take any [two dominant source weights](../../../lean/Upq/Shapes.lean#L13),
   the first nonnegative and the second nonpositive. For their
   [target weight](../../../lean/Upq/Shapes.lean#L30) $`\eta`$, the space $`P_\eta^0`$
   is the [orthogonal direct sum](../../../lean/Upq/OscillatorResults.lean#L122) of the
   highest weight spaces of $`X`$ with the [multiplicities](../../../lean/Upq/Schur.lean#L109)
   in the tensor product of the two compact types, the first shifted by $`(a,b)`$.
   Each summand map $`j`$ is conjugate-linear with $`m(jy,jx)=H_X(x,y)`$.
2. **Evaluation.** The module $`T`$ is Harish–Chandra. If $`P_\eta^0\ne0`$,
   then $`\eta`$ is a target weight as in (1). For every dominant $`\eta`$,
   the restriction of $`\pi`$ maps $`P_\eta^0`$ into the highest weight space
   of $`T`$ of weight $`\eta`$. The [dual of this map](../../../lean/Upq/SeeSaw.lean#L25)
   is injective.
3. **Simple quotients.** [Every simple quotient](../../../lean/Upq/Oscillator.lean#L51)
   of $`T`$ contains the target type attached to each occurring source type
   of [minimum degree](../../../lean/Upq/Degree.lean#L21) relative to $`(a,b)`$.
   The two weights in (1) are then the [positive and negative parts](../../../lean/Upq/Shapes.lean#L69)
   after subtracting $`(a,b)`$ from the two rows.
   For every real infinitesimal character $`\Lambda`$ of $`X`$, each such quotient
   has [infinitesimal character](../../../lean/Upq/ThetaStage.lean#L18)
   $`\bigl(\Lambda-(a+b)/2,\rho_{r+s-p-q}\bigr)+(q-p)/2`$,
   with scalar shifts applied coordinatewise.
4. **Two new columns.** There is a [degree-preserving inclusion](../../../lean/Upq/FockDegrees.lean#L58)
   $`J:P\to P'`$ at ranks $`(r+1,s+1)`$ preserving the old compact actions
   with new diagonal weights $`0,q-p`$. For each $`t\in\mathbb R^d`$ there are
   [real sequences](../../../lean/Upq/OscillatorResults.lean#L97) $`u_i(k)`$, $`1\leq i\leq d`$,
   with $`\sum_{k\geq0}u_i(k)=1`$ and $`u_i(k+1)=u_i(k)\tanh^2(t_i)`$.
   For all $`x,y\in P`$, $`C'(Jx,Jy;t)=(\prod_i u_i(0))C(x,y;t)`$.
5. **Integral pairing.** For $`r+s\geq N`$, every $`C(x,y;\cdot)`$ is
   $`\mu`$-integrable, continuous at zero and equal there to $`\mathrm{Re}\,m(x,y)`$.
   There exist a [surjection of target modules](../../../lean/Upq/OscillatorResults.lean#L158)
   $`Q:B\to T`$, a linear map $`\iota:P\to B`$, an action $`\rho`$ of the
   complexified source Lie algebra $`\mathfrak g`$ on $`B`$ and a target-invariant
   Hermitian form $`H`$ on $`B`$. They satisfy $`Q\iota=\pi`$ and
   $`\ker Q\subseteq\mathrm{span}_{\mathbb C}\{\rho(Z)v:Z\in\mathfrak g,\ v\in B\}`$.
   For all $`Z\in\mathfrak g`$, $`v,w\in B`$ and $`x,y\in P`$,
   $`H(\rho(Z)v,w)=0`$ and $`\mathrm{Re}\,H(\iota x,\iota y)=\int C(x,y;t)\,d\mu(t)`$.

For the polynomial oscillator representation $`\mathcal P`$ of
[Folland](https://press.princeton.edu/books/ebook/9781400882427/harmonic-analysis-in-phase-space-pdf), Chapter 4, [Lemma 3](#harmonic-evaluation) takes $`B=\mathcal P\otimes X^\vee`$, $`P=B^{U(p)\times U(q)}`$
and $`Q`$ the quotient by the infinitesimal action. In this realization the inclusion in (5) holds with equality. For (2), put $`\pi=Q|_P`$. The dual of the restriction of $`\pi`$
to $`P_\eta^0`$ is identified with restriction to the harmonic generators in the compact spectrum calculation
of [Loke–Ma, §1 and Proposition 2.1, (7)–(9)](https://arxiv.org/pdf/1302.1031#page=7). Lean uses [injectivity of the dual map](../../../lean/Upq/SeeSaw.lean#L32) to obtain surjectivity
on highest weight spaces. For the joint harmonics in (1) and the two
quotient assertions in (3), see [Paul](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=4), Lemma 2.5 and Theorems 2.2(2) and 2.11.

For (4), [Lemma 5](#adding-opposite-columns) computes the coefficient of the two new columns using
the vacuum coefficient in [Weedbrook et al., (40)–(41)](https://arxiv.org/pdf/1110.3234#page=8) and [He, (1) and the Cartan determinant calculation on p. 11](https://www.math.lsu.edu/~hongyu/pub/fun_thetaf.pdf#page=11). Lean derives the [factor](../../../lean/Upq/OscillatorResults.lean#L53)
$`\prod_i\cosh(t_i)^{-2}`$ from the recurrence.

For (5), [Lemma 4](#convergence-for-hermitian-sources) verifies the convergence condition of [Sun–Zhu](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf#page=5), Definition 2.2,
with one threshold and measure for all sufficiently large ranks, even
when $`X`$ is nonunitary. Equations (2.1)–(2.2) give the integral pairing.
Equation (2.3) takes the quotient by its left kernel. Here Lean [descends the form](../../../lean/Upq/OscillatorResults.lean#L170) to
$`B/\ker Q`$ using only $`\ker Q\subseteq\mathrm{rad}\,H`$.
The [orthogonal sum](../../../lean/Upq/OscillatorResults.lean#L129), vacuum factor and [common finite measure](../../../lean/Upq/OscillatorResults.lean#L203) then give the [limit of forms](../../../lean/Upq/OscillatorLimit.lean#L57) and [transfer of signs](../../../lean/Upq/StableSigns.lean#L28) in Lean.

## The ordinary principal series

**Lemma 6 (uniqueness of the principal series).** Use the [coordinates of entry 3](admissions.md#3-the-compact-picture-and-elementary-intertwining-operators).
Fix the paired vectors, the angular weights $`\gamma`$, the real exponents $`\nu`$
and the permutation $`\sigma`$. Let $`T`$ be a Harish–Chandra module with a functional
$`e`$ satisfying [compact Frobenius reciprocity](../../../lean/Upq/FlagCoordinates.lean#L40)
and the [differentiated transformation law](../../../lean/Upq/NormalizedFlag.lean#L19).
Then $`v\mapsto(k\mapsto e(kv))`$ is the unique isomorphism from $`T`$ to the
compact realization of $`I_\sigma(\gamma,\nu)`$ preserving evaluation at the identity.

**Proof.** Put $`K=U(p)\times U(n)`$, $`p\ge n`$, and
$`K_M=U(p-n)\times U(1)^n`$. The character on the first factor
is trivial. On the circles it is $`\chi_\gamma(z)=\prod_i z_i^{\gamma_i}`$.
Use left covariance and right translation. By
[Vogan, Definition 4.1.11 through (4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80),
restriction of normalized induction to $`K`$ gives the compact induction
with evaluation at the identity. For $`i=\sigma(j)`$, the lines spanned by
$`x_i`$ and $`y_i`$ occupy positions $`j`$
and $`p+n-1-j`$. The half-modulus contributes
$`\pm(p+n-1-2j)/2`$. The character
$`(z/|z|)^{\gamma_i}|z|^{2\nu_i}`$ contributes
$`\gamma_i/2\pm\nu_i`$. Strictly upper blocks in the isotropic order
act trivially on the evaluating line, and the residual compact action is trivial. These are precisely the seven differential conditions. Finite length
for this choice of induction follows from [Vogan, Lemma 3.2](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-exposition-of-salamanca-vogan.pdf#page=8).

On a finite-dimensional compact submodule the Levi differential condition
integrates to covariance by connectedness of $`K_M`$. Send $`v`$ to
the function $`k\mapsto e(kv)`$. For each simple $`K`$-module $`W`$,
composition with this map identifies the two spaces of maps from
$`W`$ with $`\mathrm{Hom}_{K_M}(W,\chi_\gamma)`$, by
[the universal property](../../../lean/Upq/FlagCoordinates.lean#L40)
and compact Frobenius reciprocity. Since both modules are algebraic direct sums of simple
$`K`$-modules by [complete reducibility](../../../lean/Upq/CompactResolution.lean#L165),
the map is an isomorphism. Evaluation on every translate forces uniqueness.

Write $`\mathfrak b`$ for the complexified Lie algebra of $`P_\sigma`$ and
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

### Principal series hypotheses

Use the [notation for normalized induction](admissions.md#normalized-real-parabolic-induction).

For all $`p\geq n\geq0`$ and every $`\gamma`$ there are
paired coordinates, a [common compact representation](../../../lean/Upq/InductionSpace.lean)
with evaluation $`e`$ and a positive definite Hermitian form. All $`I_\sigma(\gamma,\nu)`$
are Harish–Chandra modules on this space. The form is the
[compact average](../../../lean/Upq/CompactIntegral.lean#L19) of $`\overline{e(kx)}e(ky)`$
for a probability measure. It is invariant under the compact action and
pairs the actions at $`\nu`$ and $`-\nu`$ contragrediently.

Put $`K=U(p)\times U(n)`$, $`K_M=K\cap P_\sigma`$ and
$`\chi_\gamma=\chi_{\gamma,\nu}|_{K_M}`$. Write $`\mathfrak k,\mathfrak k_M`$
for the complexified Lie algebras of $`K,K_M`$.

1. The functional $`e`$ transforms under $`\mathfrak k_M`$ by $`d\chi_\gamma`$.
   For every finite-dimensional $`\mathfrak k`$-module $`W`$ spanned by
   [integral weight vectors](../../../lean/Upq/CompactDifferential.lean#L23),
   [composition with $`e`$](../../../lean/Upq/FlagCoordinates.lean#L40) gives a bijection
   $`\mathrm{Hom}_{\mathfrak k}(W,I_\sigma(\gamma,\nu))\simeq\mathrm{Hom}_{\mathfrak k_M}(W,\mathbb C_{d\chi_\gamma})`$.
2. For all $`v\in I_\sigma(\gamma,\nu)`$ and $`Z`$ in the complexified Lie algebra of $`P_\sigma`$,
   $`e(Zv)=d(\chi_{\gamma,\nu}\delta_{P_\sigma}^{1/2})(Z)e(v)`$,
   where $`\delta_{P_\sigma}`$ is the parabolic modulus.
   In [matrix coordinates](../../../lean/Upq/NormalizedFlag.lean#L19) the diagonal scalars on
   $`x_i,y_i`$ for $`i=\sigma(j)`$ are $`\gamma_i/2\pm(\nu_i+(p+n-1-2j)/2)`$,
   respectively. The nilradical and residual compact Lie algebra act trivially
   on the one-dimensional space on which the character acts.
3. There is a [Lie algebra intertwiner](../../../lean/Upq/FlagIntertwiners.lean#L101) changing the sign of a last exponent $`t\geq0`$. It acts on the $`U(p)`$-fixed
   vectors by the [constant harmonic scalar](../../../lean/Upq/InducedActions.lean#L34)
   of a nonzero family satisfying the [two harmonic transitions](../../../lean/Upq/HarmonicTransition.lean#L27).
4. For adjacent exponents with difference $`t\geq0`$, there is a Lie algebra intertwiner interchanging the factors.
   For either choice of labelling put $`d=|\gamma_i-\gamma_j|`$ and let
   $`I_l`$ be the [radial integral](../../../lean/Upq/FlagIntertwiners.lean#L19).
   There exist $`z_k>0`$ tending to $`t`$ and scalars $`c_k`$ such that
   [simultaneously for all $`l`$](../../../lean/Upq/FlagIntertwiners.lean#L57),
   $`c_k I_l(z_k)\to u_l`$, with some $`u_l\ne0`$. If evaluation on a
   [compact summand](../../../lean/Upq/CompactPicture.lean#L27) is represented by a
   weight vector of weight $`\gamma`$ with [eigenvalue](../../../lean/Upq/WeightSpectrum.lean#L11)
   $`l(d+l+1)`$ for $`E^*E`$, where $`E`$ is the [raising matrix unit](../../../lean/Upq/Exchange.lean#L48),
   then the intertwiner multiplies that evaluation by $`u_l`$.

Restriction to the compact group and induction in stages
give this realization by [Vogan, Proposition 4.1.12 and (4.1.13)–(4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80)
and [Proposition 4.1.18](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=82).
[Lemma 6](#the-ordinary-principal-series) verifies the two evaluation laws and the normalization. For the unnormalized operators, [Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27), Theorem 4.2(iii),
(6.3), (6.6), Theorem 6.6 and Proposition 7.1(i), (iii)–(iv), give the
convergent integral, continuation, intertwining, change of axes and adjoints.
The [last-axis calculation](#the-last-axis-integral) uses the harmonic transitions of [Howe–Tan](https://arxiv.org/abs/math/9301214), §4, Lemma 4.1.
For the $`\mathrm{SL}_2(\mathbb C)`$ integral of [Garrett](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf#page=3), §2, [Lemma 8](#the-two-axis-integral) takes
$`z_k=t+1/(k+1)`$ and $`c_k=z_k+d/2`$ simultaneously for all strings.
Lean [obtains each individual realization](../../../lean/Upq/FlagIntertwiners.lean#L160), proves the [gamma recurrence](../../../lean/Upq/FlagIntertwiners.lean#L34) and [passes to the limit](../../../lean/Upq/FlagIntertwiners.lean#L62) before composing the operators.

### Quotients on chamber walls

For a finite-length Harish–Chandra module $`I`$, generation by its lowest
$`K`$-types is equivalent to the assertion that every irreducible quotient contains
one of these types. Indeed, if the submodule generated by the lowest types is
proper, the quotient by it has an irreducible quotient containing none of them,
by exactness of the compact isotypic projections. Conversely, a surjection
which kills every generating type must vanish.

**Lemma 7 (entry 4).** For any angular weights $`\gamma`$, suppose $`\nu_i\geq0`$
for every $`i`$ and $`\nu\circ\sigma`$ is weakly decreasing. Then the highest
weight spaces of the lowest compact types generate $`I_\sigma(\gamma,\nu)`$
under the complexified Lie algebra.

**Proof.** By Lemma 6 it suffices to work with ordinary normalized induction.
Group equal positive exponents into sets of sizes $`m_1,\ldots,m_k`$, with
values $`t_1>\cdots>t_k>0`$. Absorb the $`z`$ zero exponents into the residual
unitary factor. The resulting real Levi subgroup is

$$
 L=\prod_{j=1}^k\mathrm{GL}_{m_j}(\mathbb C)\times U(p-n+z,z).
$$

First set all radial exponents to zero. Induction from the minimal
parabolic to $`L`$ gives a unitary tempered representation of finite
length. Write it as a direct sum of irreducible tempered modules $`W_i`$.
By [Vogan, Proposition 4.1.18](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=82),
induction in stages expresses $`I_\sigma(\gamma,\nu)`$ as the direct sum
of the normalized inductions $`I_i(\nu)`$ from

$$
 W_i\otimes\prod_{j=1}^k|\det_{\mathbb C}|^{2t_j}.
$$

Each $`I_i(\nu)`$ has the same compact restriction as $`I_i(0)`$.
The full zero-parameter module is induced from a discrete series of
the compact part of the minimal Levi. By Knapp, *Representation Theory
of Semisimple Groups*, Theorem 15.9, as applied in
[Afgoustidis, proof of Lemma 4.2](https://arxiv.org/pdf/1510.02650#page=10),
the lowest compact types of the full module are the disjoint union of
the lowest compact types of its irreducible constituents. Every nonzero
summand $`I_i(0)`$ therefore contains a type of the minimum norm for
the full module. This remains true for $`I_i(\nu)`$.

The character on the displayed general linear factors is strictly
dominant for the outer parabolic. By the [Langlands quotient theorem,
Sakellaridis, Definition 10.5.1 and Theorem 10.5.2](https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=140),
each $`I_i(\nu)`$ has a unique irreducible quotient. If $`k=0`$, the outer
induction is the identity and this follows from irreducibility of $`W_i`$.

The original minimal parameter is weak in the sense of
[Adams–van Leeuwen–Trapa–Vogan, Definition 6.3](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=33).
The imaginary roots are those of the residual compact factor, with
parameter its half-sum. By [Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51)
the full module is a direct sum of standard modules with distinct
irreducible quotients. In particular its largest semisimple quotient
has multiplicity one in each constituent. The same holds for each
direct summand $`I_i(\nu)`$, so its largest semisimple quotient is
simple. Each $`I_i(\nu)`$ is therefore indecomposable. By Krull–Schmidt
for finite-length modules it is one of the standard summands.
[Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=35)
shows that its lowest compact types survive in the quotient.

A proper Lie submodule containing all the indicated highest weight
spaces would be stable under $`K`$ by local finiteness and connectedness.
A simple quotient of the resulting nonzero quotient would kill all
lowest types. Exactness of taking compact isotypic components contradicts
the preceding paragraph. $`\square`$

## Intertwining integrals

**Entry 3.** Use the compact picture of Lemma 6 with probability Haar
measure. In the formulation involving a compact group of separating
points, its image is the entire compact real form. Indeed the image is
closed and Zariski dense. A proper closed subgroup would admit a
nonconstant continuous function on its coset space. By Peter–Weyl,
averaging a sufficiently close finite sum of matrix coefficients over
the subgroup would give a nonconstant invariant matrix coefficient.
Each coefficient extends to a regular function on the complexification
by the [highest weight classification](admissions.md#the-algebraic-pair).
Its constancy on the subgroup would therefore imply constancy everywhere. Thus Haar probability pushes forward
to Haar probability. The integral is positive definite because the
functions are continuous and Haar measure has full support. The
opposite-parameter pairing follows by change of variables on the compact
quotient. The two half-moduli give the Jacobian and the opposite real
characters cancel. On complex compact points the identity follows by
continuation from the real form, with compact conjugation on the first
argument.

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
[the finite sum](../../../lean/Upq/FlagIntertwiners.lean#L19),
$`I_0(z)=1/(z+m/2)`$. The [gamma recurrence](../../../lean/Upq/FlagIntertwiners.lean#L34)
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
Induction in stages gives the operator on the full induced module. $`\square`$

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

[Interchanging two consecutive inducing factors](../../../lean/Upq/AdjacentFlags.lean#L64)
uses one intertwiner in the common compact picture of entry 3.

## Normalization and the three ranges

**Convention for entries 5–12.** Let $`\mathfrak q=\mathfrak l+\mathfrak u`$
be the block upper triangular parabolic and put $`K_L=K\cap L`$,
$`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$.
Write $`\mathcal R^j_{\mathfrak q}Z`$ for normalized right induction.
Inflate $`Z`$ trivially on the radical, tensor with
$`\det\mathfrak u`$, coinduce from $`\mathfrak q`$ with the $`K_L`$-finite
condition and take the $`j`$th right derived Zuckerman functor.
These are [the operations used here](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L215).
In matrix coordinates the compact subgroup is the block diagonal product
on the two rows.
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

**Entry 5.** The restriction of $`\rho_{\mathfrak l}`$ to the Levi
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

**Entry 6.** The equivalent [ordering test](../../../lean/Upq/Aq/Transitivity.lean#L20)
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

**Entry 7.** Consider the [functional on the Levi enveloping algebra](../../../lean/Upq/Aq/MiddleGood.lean#L25).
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

## The block labels

**Definitions for entries 8–10.** Write $`N=p+q`$. A datum $`D`$ for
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

**Entries 8–9.** Start with a lowest type of the given irreducible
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
inducing line for the stabilizer of the nested isotropic subspaces in this block. Conversely a covariant functional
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
In entry 9 the unpaired upper contents are $`\rho_h`$ and there
are no unpaired lower positions. Subtracting $`\rho_h`$ gives the trivial
residual representation. Repeated exponents allow several dominant
orders, all giving isomorphic inductions by
[Adams–van Leeuwen–Trapa–Vogan, Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51).
Lemma 6 applies to every realization.

### Orientation and the two multisets

**Lemma 10 (entry 8(b)).** Let $`D,E`$ label simple Harish–Chandra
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

See the [calculation of the outer half-sum](dependence.md#the-shift-in-entry-10) for the distinction between the two shifts in Wong–Zhang, §2.3.

**Lemma 11 (entry 10).** Let $`N,m>0`$ and let $`X`$ be a simple Harish–Chandra module with labels $`D`$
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
and $`U_n=\mathfrak u\cap\mathfrak p`$. In entries 11–12 use the single
convention

$$
 \mathcal E_{\mathfrak q}(Z)=
 \sum_{j=0}^{2S}(-1)^{j+S}[\mathcal R^j_{\mathfrak q} Z].
$$

For finite-dimensional $`Z`$ the [relative complex](../../../lean/Upq/Aq/BoundedInduction.lean)
bounds the degree and [entry 8](admissions.md#8-classification-of-irreducible-harish-chandra-modules-with-real-infinitesimal-character)
gives [finitely many possible lowest compact types](../../../lean/Upq/Aq/FiniteTests.lean)
at each integral infinitesimal character. [Exactness of compact multiplicities](../../../lean/Upq/Aq/SpectralLength.lean)
therefore bounds the length of each admissible module with that character.
[Additivity](../../../lean/Upq/Aq/InductionExact.lean) gives the result for all
finite-dimensional coefficients. In entry 11 the hypothesis of
concentration reduces the sum to the given Harish–Chandra module.

**Lemma 12 (entries 11 and 12).** For a finite simple compact test $`F`$ the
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
multiplicity in degree $`S`$. $`\square`$

For entry 11, a mixed rectangle from a later compact row $`B`$ to an
earlier row $`A`$ is $`A\otimes B^*`$. In the symmetric algebra first decompose
under the two groups separately, with multiplicities the dimensions of
the joint highest weight spaces in the matrix polynomial algebra.
The use of $`B^*`$ dualizes the second factor. The determinant contributes
$`\dim B`$ to each coordinate on $`A`$ and $`-\dim A`$ to each coordinate on $`B`$.
On a row outside the distinguished block, at most one nonconstant
factor occurs. On the distinguished block tensor adjunction moves
the finite-dimensional factors to the test. This gives exactly
[the multiplicity in entry 11](../../../lean/Upq/Aq/CompactEuler.lean#L287).
The [diagonal pairing of partitions](../../../lean/Upq/Aq/RectangularCauchy.lean#L64)
and the [finite sum](../../../lean/Upq/Aq/CompactEuler.lean#L351) are proved in Lean.

### Compact multiplicity pairing

Use the [compact root spaces and Euler class](admissions.md#euler-classes-and-compact-multiplicities).

Suppose $`\mathcal R_P^\bullet Z`$ is concentrated and
$`Y\simeq\mathcal R_P^{S_P}Z`$ is Harish–Chandra. The
[coefficient](../../../lean/Upq/Aq/CompactEuler.lean#L125) $`Z`$ is a determinant line,
possibly tensored with a Harish–Chandra module on one distinguished block.
Write $`U_n`$ as a [nonempty family of rectangles](../../../lean/Upq/Aq/CompactEuler.lean#L211)
$`A\otimes B^*`$, with $`A`$ and $`B`$ the earlier and later compact rows of
opposite signs in different blocks. Include every nonzero rectangle once.
Zero-dimensional rectangles are allowed. Each row outside the distinguished
block meets at most one rectangle.

For each simple compact type $`F`$ there is a [finite expansion](../../../lean/Upq/Aq/Blattner.lean#L160)
in irreducible compact Levi characters $`\chi_i`$ with integral coefficients $`c_i`$ such that

$$
 \mathrm{ch}(F|_{K_L})\sum_j(-1)^j\mathrm{ch}(\bigwedge^j U_c^*)
   =\sum_i c_i\chi_i,\qquad
 [Y:F]_K=\sum_i c_i m_i .
$$

Here $`[Y:F]_K`$ denotes compact multiplicity. The [multiplicity](../../../lean/Upq/Aq/CompactEuler.lean#L287)
$`m_i`$ of $`\chi_i`$ in $`Z|_{K_L}\otimes\det U_n\otimes\mathrm{Sym}\,U_n`$
uses the dimensions of the joint highest weight spaces in each matrix
polynomial algebra. The two highest weights are summed independently.

[Vogan, Theorem 6.3.12, pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190)
applies to finite-length inducing modules. [Lemma 12](#euler-classes-and-finite-characters)
identifies the compact cochain pairing and the sign in degree $`S_P`$.
Lean proves the [Cauchy decomposition](../../../lean/Upq/Aq/RectangularCauchy.lean#L64),
[finite support](../../../lean/Upq/Aq/CompactEuler.lean#L351) and the [two-rectangle formula](../../../lean/Upq/Aq/CompactEuler.lean#L474).
The distinguished block may be infinite-dimensional.

### The compact formula

**Entry 12.** Apply Lemma 12 to a finite-dimensional $`Z`$. For a
compact test $`F`$, the dual of the first argument contributes
$`\mathrm{ch}(F^*)\prod_{\alpha\in\Phi(U_c)}(1-e^\alpha)`$, where
$`\Phi(U_c)`$ is the set of roots of the compact nilradical.
By [Weyl integration, Conrad–Landesman, Theorem 15.3](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=66),
the compact Levi contributes

$$
 \frac{1}{|W_{K_L}|}
 \prod_{\alpha\in\Delta_{K_L}^+}(1-e^\alpha)(1-e^{-\alpha}).
$$

The disjoint union of $`\Phi(U_c)`$ and $`\Delta_{K_L}^+`$ is $`\Delta_K^+`$.
For each weight $`\beta`$ of $`U_n`$, the determinant times the symmetric
algebra contributes $`\sum_{k\ge1}e^{k\beta}`$. Grade every coordinate of
block $`i`$ by $`-i`$. All these weights have strictly positive grade, so
only finitely many terms contribute to the constant term for fixed
$`Z,F`$. This justifies the expansion term by term, as in
[Vogan, (6.3.13)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190).
The full complex Levi character is invariant under permutations within
each block. Consequently the formula is independent of the assignment
of coordinates to the two compact rows with the prescribed block sizes.
