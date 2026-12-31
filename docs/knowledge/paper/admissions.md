# Assumptions and references

Each **Assumption** states one of the 22 project axioms. The **Reference**
identifies the external results. The **Justification** explains how they apply.
The [Lean dependencies](dependence.md#which-assumptions-are-used) include
axioms whose [proofs are given in prose](Justification.md).

| Result | Project axioms used |
| --- | ---: |
| [Theorem 1.1](../../../lean/Upq/Main.lean) | 10 |
| [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), each of its eight forms | 18 |
| [Corollary 1.4](../../../lean/Upq.lean) | 22 |

The two theorems share six assumptions. The [counts](../../../lean/verification/dependencies.txt)
exclude the logical axioms `propext`, `Classical.choice` and `Quot.sound`.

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

**Assumption.** For all integers $`p,q\geq0`$ there exists an [algebraic Harish–Chandra pair](../../../lean/Upq/Statement.lean#L23)
for $`U(p,q)`$ in the ABPTV and FPP coordinates. Its Lie algebra is
$`\mathfrak{gl}_{p+q}(\mathbb C)`$ and its complexified compact group is
$`\mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)`$. The data include the
real coordinate Hopf algebra, block inclusions, involutions, a compact group of
real points separating regular functions, all simple compact types with their highest
weights and two rational actions on $`\mathbb C^{pq}`$. The [assignment to block data](../../../lean/vendor/FPP/ClassicalFPP/ExternalUnitarySignatures.lean#L27)
must give an irreducible Harish–Chandra module for each valid datum.

**Lean declaration.** [`Upq.External.standardPair`](../../../lean/Upq/StandardPair.lean#L9). [Printed type](../../../lean/verification/axiom-statements.txt#L1).

**Reference.** For the block diagonal maximal compact subgroup $`K=U(p)\times U(q)`$,
see [Kobayashi, §2.3, p. 22](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/18-Memoirs92.pdf#page=26)
and [Knapp, Proposition 7.19(a), p. 448](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=466).
For the compact types see [Etingof, Theorem 25.17](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=138)
and [§27.3](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=147).

**Justification.** [Lemmas 1–2](Justification.md#the-algebraic-pair) give the maximal compact
subgroup, its complexification and separation by real points. The off-diagonal blocks
provide the rational actions. The trivial module suffices for the assignment
above. [Entry 15](#15-block-data-for-a-simple-module-of-real-infinitesimal-character)
relates the block data to a prescribed module.

## Invariant theory

### 2. Traces of oriented cycles

**Assumption.** Fix integers $`p,q,n\geq0`$. For complex matrices $`X,Y,Z`$ of size $`p+q`$, let
$`F(X,Y,Z)=\mathrm{tr}(Y L(X)(Z))`$, where $`L(X)`$ is a linear endomorphism
of the matrix space with entries homogeneous of degree $`n`$ in $`X`$.
Suppose that at every triple the derivative of $`F`$ in the direction
$`([X,E],[Y,E],[Z,E])`$ vanishes for each matrix unit $`E`$ in either diagonal
block. Then $`F`$ is a linear combination of [products of traces](../../../lean/Upq/TraceTheorem.lean#L23)
of words in $`X,Y,Z,J`$, where $`J=\mathrm{diag}(I_p,-I_q)`$. The products
may have arbitrary multidegrees.

**Lean declaration.** [`Upq.External.traceGenerators`](../../../lean/Upq/TraceTheorem.lean#L140). [Printed type](../../../lean/verification/axiom-statements.txt#L2).

**Reference.** [Craw–Yamagishi, Theorem 2.2(a), p. 5](https://arxiv.org/pdf/2312.08527#page=5) gives the trace generators
when the group acts at every vertex. See [Etingof, §7, Theorem 7.5](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf) for the exponential map.

**Justification.** By linearity the derivative vanishes for every block diagonal $`E`$.
Hence $`F`$ is constant along conjugation by $`\exp(-tE)`$. Exponentials generate
the connected complex block group. Take the four blocks of each matrix as
arrows between the two vertices. A cycle trace is a trace with projections
$`(I\pm J)/2`$ inserted. Expanding gives the asserted words. A vertex of
dimension zero can be omitted. Lean proves the [derivative condition](../../../lean/Upq/TraceTheorem.lean#L60)
for the kernel in question and [extracts multidegree](../../../lean/Upq/TraceTheorem.lean#L146)
$`(n,1,1)`$ by [homogeneous projection](../../../lean/Upq/GradedSpan.lean#L11).

### 3. Contractions of vectors and covectors

**Assumption.** Let $`p,n,r\geq0`$ be integers. Write $`X=\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)`$
with diagonal blocks of sizes $`p,n`$. Let $`f`$ be a homogeneous polynomial of
degree $`r`$ in the entries of $`X`$, unchanged on replacing $`A`$ by zero.
Suppose $`df_X([X,E])=0`$ for every $`X`$ and every matrix unit $`E`$ in
the $`p\times p`$ block. Then $`f`$ is a linear combination of products of
the entries of $`D`$ and $`CB`$. Products of all degrees are allowed, including the empty product.

**Lean declaration.** [`Upq.External.contractionGenerators`](../../../lean/Upq/VectorCovectors.lean#L51). [Printed type](../../../lean/verification/axiom-statements.txt#L6).

**Reference.** [Craw–Yamagishi, Theorem 2.2(b), p. 5](https://arxiv.org/pdf/2312.08527#page=5) gives the entries of paths
between vertices on which the group acts trivially. Part (a) also allows
traces of cycles entirely among the other vertices.

**Justification.** On $`A=0`$, the derivative argument of entry 2 gives invariance under
$`(B,C,D)\mapsto(gB,Cg^{-1},D)`$ for $`g\in\mathrm{GL}_p(\mathbb C)`$.
The arrows are $`B:\mathbb C^n\to\mathbb C^p`$, $`C:\mathbb C^p\to\mathbb C^n`$
and $`D:\mathbb C^n\to\mathbb C^n`$. No cycle stays at $`\mathbb C^p`$.
Every path from $`\mathbb C^n`$ back to itself is a product of $`D`$ and
$`CB`$, with [entries](../../../lean/Upq/VectorCovectors.lean#L19) $`(CB)_{ji}=\sum_a C_{ja}B_{ai}`$.
Independence of $`A`$ gives the claim on all matrices. If $`p=0`$, only $`D`$
remains. If $`n=0`$, $`f`$ is constant. Lean proves the [degrees of the generators](../../../lean/Upq/VectorCovectors.lean#L24)
and [extracts degree](../../../lean/Upq/VectorCovectors.lean#L58) $`r`$.

## Ordinary theta correspondence

### 4. Ordinary oscillator realizations and the integral on tensors

A [source](../../../lean/Upq/Datum.lean#L11) is an irreducible Harish–Chandra module
of integral infinitesimal character with an invariant Hermitian form positive
on a specified lowest compact type of multiplicity one. Write $`\rho_k`$ for
$`((k-1)/2,(k-3)/2,\ldots,(1-k)/2)`$, with $`\rho_0`$ empty.

**Assumption.** Fix a source $`(X,H_X)`$ for $`U(p,q)`$ with $`p,q>0`$ and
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
   is bijective.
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
   $`\ker Q=\mathrm{span}_{\mathbb C}\{\rho(Z)v:Z\in\mathfrak g,\ v\in B\}`$.
   For all $`Z\in\mathfrak g`$, $`v,w\in B`$ and $`x,y\in P`$,
   $`H(\rho(Z)v,w)=0`$ and $`\mathrm{Re}\,H(\iota x,\iota y)=\int C(x,y;t)\,d\mu(t)`$.

**Lean declaration.** [`Upq.External.ordinaryFock`](../../../lean/Upq/OscillatorResults.lean#L192). [Printed type](../../../lean/verification/axiom-statements.txt#L12).

**Reference.** [Folland](https://press.princeton.edu/books/ebook/9781400882427/harmonic-analysis-in-phase-space-pdf), Chapter 4, gives the oscillator representation.
[Loke–Ma, §1 and Proposition 2.1, (7)–(9)](https://arxiv.org/pdf/1302.1031#page=7) describe the full lift and its compact spectrum.
[Paul](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=4), Theorem 2.2(2), Lemma 2.5 and Theorem 2.11, treats minimum degrees,
joint harmonics and infinitesimal characters, respectively. For the vacuum coefficient see
[Weedbrook et al., (40)–(41)](https://arxiv.org/pdf/1110.3234#page=8) and [He, (1) and the Cartan determinant calculation on p. 11](https://www.math.lsu.edu/~hongyu/pub/fun_thetaf.pdf#page=11). [Sun–Zhu](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf#page=5), Definition 2.2 and (2.1)–(2.2), give the integral pairing
under a convergence hypothesis. Equation (2.3) takes the quotient by the
left kernel of that pairing.

**Justification.** [Lemma 3](Justification.md#harmonic-evaluation) takes $`B=\mathcal P\otimes X^\vee`$
for the polynomial oscillator representation $`\mathcal P`$, $`P=B^{U(p)\times U(q)}`$
and $`Q`$ the quotient by the infinitesimal action. This gives
$`\pi=Q|_P`$ in (2) and the kernel formula in (5). [Lemma 4](Justification.md#convergence-for-hermitian-sources)
gives one threshold and measure without assuming unitarity of $`X`$.
[Lemma 5](Justification.md#adding-opposite-columns) treats the two new columns.
Lean uses [injectivity of the dual map](../../../lean/Upq/SeeSaw.lean#L32) to obtain
surjectivity on highest weight spaces. It [descends the form](../../../lean/Upq/OscillatorResults.lean#L170)
using $`\ker Q\subseteq\mathrm{rad}\,H`$. Equality is unnecessary.
The recurrence in (4) gives the [factor](../../../lean/Upq/OscillatorResults.lean#L53)
$`\prod_i\cosh(t_i)^{-2}`$. With the [orthogonal sum](../../../lean/Upq/OscillatorResults.lean#L129)
and [common finite measure](../../../lean/Upq/OscillatorResults.lean#L204), Lean proves the
[limit of forms](../../../lean/Upq/OscillatorLimit.lean#L57) and [transfer of signs](../../../lean/Upq/StableSigns.lean#L28).

## Normalized real parabolic induction

### 5. Existence of the normalized principal series

Let $`p\geq n\geq0`$ be integers. In $`\mathbb C^{p+n}`$ with the standard Hermitian form of signature $`(p,n)`$, pair each negative
coordinate vector $`b_i`$ with a distinct positive coordinate vector $`a_i`$.
Put $`x_i=(a_i+b_i)/\sqrt2`$ and $`y_i=(a_i-b_i)/\sqrt2`$.
A permutation $`\sigma`$ of $`0,\ldots,n-1`$ determines the complete isotropic flag

$$
0=F_0\subset F_1\subset\cdots\subset F_n,\qquad
F_j=\mathrm{span}_{\mathbb C}\{x_{\sigma(k)}:0\leq k<j\}.
$$

Thus $`F_j`$ has dimension $`j`$ and the form vanishes on $`F_j\times F_j`$.
Let $`P_\sigma`$ be the subgroup of $`U(p,n)`$ preserving every $`F_j`$.

For $`g\in P_\sigma`$ let $`z_{\sigma(j)}(g)`$ denote its scalar action on the line
$`F_{j+1}/F_j`$. Given angular weights $`\gamma\in\mathbb Z^n`$ and real exponents
$`\nu\in\mathbb R^n`$, write $`I_\sigma(\gamma,\nu)`$ for the Harish–Chandra module
of the normalized principal series induced from the character

$$
\chi_{\gamma,\nu}(g)=\prod_{i=0}^{n-1}
\left(\frac{z_i(g)}{|z_i(g)|}\right)^{\gamma_i}|z_i(g)|^{2\nu_i}.
$$

**Assumption.** For every algebraic pair of ranks $`p,n`$ as above and every
$`\gamma,\nu,\sigma`$, there exist paired coordinates, a Harish–Chandra module
$`T`$ and a linear functional $`e:T\to\mathbb C`$ with the following two properties.
Put $`K=U(p)\times U(n)`$, $`K_M=K\cap P_\sigma`$ and
$`\chi_\gamma=\chi_{\gamma,\nu}|_{K_M}`$. Write $`\mathfrak k,\mathfrak k_M`$
for the complexified Lie algebras of $`K,K_M`$.

1. The functional $`e`$ transforms under $`\mathfrak k_M`$ by $`d\chi_\gamma`$.
   For every finite-dimensional $`\mathfrak k`$-module $`W`$ spanned by
   [integral weight vectors](../../../lean/Upq/CompactDifferential.lean#L23),
   [composition with $`e`$](../../../lean/Upq/FlagCoordinates.lean#L40) gives a bijection
   $`\mathrm{Hom}_{\mathfrak k}(W,T)\simeq\mathrm{Hom}_{\mathfrak k_M}(W,\mathbb C_{d\chi_\gamma})`$.
2. For all $`v\in T`$ and $`Z`$ in the complexified Lie algebra of $`P_\sigma`$,
   $`e(Zv)=d(\chi_{\gamma,\nu}\delta_{P_\sigma}^{1/2})(Z)e(v)`$,
   where $`\delta_{P_\sigma}`$ is the parabolic modulus.
   In [matrix coordinates](../../../lean/Upq/NormalizedFlag.lean#L19) the diagonal scalars on
   $`x_i,y_i`$ for $`i=\sigma(j)`$ are $`\gamma_i/2\pm(\nu_i+(p+n-1-2j)/2)`$,
   respectively. The nilradical and residual compact Lie algebra act trivially
   on the one-dimensional space on which the character acts.

Such data are called a [realization](../../../lean/Upq/NormalizedFlag.lean#L38) of $`I_\sigma(\gamma,\nu)`$.

**Lean declaration.** [`Upq.External.flag`](../../../lean/Upq/ParabolicParameters.lean#L40). [Printed type](../../../lean/verification/axiom-statements.txt#L24).

**Reference.** [Vogan, Definition 4.1.11, Proposition 4.1.12 and (4.1.13)–(4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80) give normalized
induction and restriction to the compact group. See [Wong–Zhang, §2.2, Method II](https://arxiv.org/pdf/2401.15660v3#page=7) for the character
$`J_1(\gamma_i,2\nu_i)`$ and [Vogan, Lemma 3.2](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-exposition-of-salamanca-vogan.pdf#page=8)
for finite length.

**Justification.** Inversion changes Vogan’s right covariance into left covariance.
Compact Frobenius reciprocity at the identity gives (1) by connectedness
of $`K`$ and $`K_M`$. Differentiating covariance gives (2). [Lemma 6](Justification.md#the-ordinary-principal-series) proves
uniqueness for fixed coordinates. The axiom asserts existence.

### 6. A nonzero support term for every occurring compact type

**Assumption.** For every [source](../../../lean/Upq/Datum.lean#L11) $`X`$ there exists a single
[valid block datum](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockData.lean#L137)
whose [base type](../../../lean/Upq/BlockEquality.lean#L12) occurs in $`X`$. For each
occurring compact type $`\mu`$ there are arrays $`\omega,\nu`$ satisfying
the following conditions.

1. The difference $`\mu-\omega`$ is a nonnegative integral sum of positive compact roots.
2. In each block of content $`c`$ and row sizes $`u,v`$, one can
   [partition the entries](../../../lean/Upq/Parabolic.lean#L45) of $`\omega`$ into
   $`\min(u,v)`$ pairs of sum $`2c`$, without a row restriction, and at most
   one remaining entry. This entry equals $`\nu_i`$ for block $`i`$.
   Put $`\nu_i=0`$ when none remains.
3. On the remaining positions let $`\kappa`$ list the contents and
   $`\rho_c,\rho_n`$ be the compact and noncompact half-sums for decreasing
   content. Then $`\nu+\rho_c`$ is dominant on each row, and for some compact
   Weyl permutation $`w`$, $`w(\nu+\rho_c)-(\kappa+\rho_n)`$ is a nonnegative
   integral sum of [positive noncompact roots](../../../lean/Upq/Parabolic.lean#L22).

**Lean declaration.** [`Upq.External.realParabolicSupport`](../../../lean/Upq/Parabolic.lean#L129). [Printed type](../../../lean/verification/axiom-statements.txt#L26).

**Reference.** [Wong–Zhang, Theorem 2.3, §2.1, Method II, steps (i)–(iii), and §2.2](https://arxiv.org/pdf/2401.15660v3#page=5) give the inducing
representation. [Vogan, (4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=81) gives compact multiplicities. For [Hecht–Schmid, Blattner’s formula](https://doi.org/10.1007/BF01404112) in these coordinates
see [Baldoni–Vergne, §2.2, equation (1)](https://webusers.imj-prg.fr/~michele.vergne/publications/discreteseries.pdf#page=13) and [§4.1](https://webusers.imj-prg.fr/~michele.vergne/publications/discreteseries.pdf#page=40).

**Justification.** [Remove all pairs](Justification.md#support-on-restriction), including those
of exponent zero. A torus component of a lifted highest vector gives (1) and
(2). A nonzero residual multiplicity forces a nonzero term of Blattner’s
formula, giving (3). The axiom requires no occurrence of $`\omega`$ itself.
Lean [passes to the prescribed lowest type and proves the inequalities](../../../lean/Upq/Parabolic.lean#L143).

### 7. The irreducible tempered module at zero radial parameter

**Assumption.** For every [ordered block datum](../../../lean/Upq/UpperTrapezoids.lean#L20)
of rectangles and upper trapezoids with zero residual weight, let $`\gamma`$
list the doubled contents of the paired positions in decreasing order, with
repetitions. For doubled content $`b`$ let $`s(b)`$ count unpaired upper
positions below $`b`$ minus those above it. The residual weight is given by
$`(b-s(b))/2`$ on the unpaired positions. Suppose the dominant compact type
$`\tau`$ has entries $`(b-s(b))/2`$ on the upper row and $`(b+s(b))/2`$ on the
lower row in each block. For every permutation $`\sigma`$, every realization of
$`I_\sigma(\gamma,0)`$ is irreducible with lowest compact type $`\tau`$.

**Lean declaration.** [`Upq.External.temperedBlocks`](../../../lean/Upq/ParabolicParameters.lean#L46). [Printed type](../../../lean/verification/axiom-statements.txt#L35).

**Reference.** [Wong–Zhang, Theorem 2.3 and §2.1, Methods I and II](https://arxiv.org/pdf/2401.15660v3#page=5) give the tempered correspondence and
the count $`2^r`$ of constituents for $`r`$ parallelograms.
[Wong, Proposition 4.5](https://arxiv.org/pdf/2210.08684#page=12) gives the inverse compact correspondence.

**Justification.** Here $`r=0`$, and the unpaired positions give the trivial residual
representation. The [row calculation](Justification.md#blocks-without-parallelograms)
identifies the lowest type in the two constructions. Lean [constructs the blocks](../../../lean/Upq/LowerType.lean#L47)
under the narrower bounds needed in the application.

### 8. Continuous parameters for rectangles and upper trapezoids

**Assumption.** Let $`X`$ be a [source](../../../lean/Upq/Datum.lean#L11) whose specified lowest
type $`\tau`$ has the rows in entry 7 for the given blocks. There exist
[nonnegative exponents](../../../lean/Upq/ParabolicParameters.lean#L23) $`\nu_i`$ and an
infinitesimal character $`\Lambda`$ of $`X`$, integral after subtraction of
$`\rho_{p+q}`$ up to permutation, with both of the following properties.

1. For each $`i`$, both $`\gamma_i/2+\nu_i`$ and $`\gamma_i/2-\nu_i`$ occur
   among the coordinates of $`\Lambda`$. The witnesses may coincide.
2. Whenever $`(\gamma_i,w_i)`$ and $`(\gamma_i,\nu_i)`$ give the same
   [multiset](../../../lean/Upq/Translation.lean#L31) and $`w\circ\sigma`$ is weakly decreasing,
   every simple quotient of any realization of $`I_\sigma(\gamma,w)`$ that
   contains $`\tau`$ is isomorphic to $`X`$.

**Lean declaration.** [`Upq.External.upperParameters`](../../../lean/Upq/ParabolicParameters.lean#L56). [Printed type](../../../lean/verification/axiom-statements.txt#L43).

**Reference.** [Wong–Zhang, Definition 2.5, Method II and the final remark of §2.2](https://arxiv.org/pdf/2401.15660v3#page=6) identify the distinguished
factor. [Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32) gives the infinitesimal character. See the [discussion on p. 34](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=34) and
[Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51) on the choice of parabolic.

**Justification.** [Inverting the compact correspondence](Justification.md#blocks-without-parallelograms)
recovers the blocks from $`\tau`$. Each paired character contributes the
two displayed coordinates. Relabelling equal exponents preserves the
distinguished factor. Part (2) is conditional on occurrence of $`\tau`$.
Entry 9 addresses that occurrence.

### 9. Survival of the lowest type in simple quotients

**Assumption.** Fix the [block data](../../../lean/Upq/UpperTrapezoids.lean#L20) of entry 7 with angular labels
$`\gamma`$, zero residual weight and prescribed lowest type $`\tau`$.
Suppose a realization of $`I_\sigma(\gamma,0)`$ is irreducible with lowest type $`\tau`$.
For every nonnegative $`\nu`$ with $`\nu\circ\sigma`$ weakly decreasing,
every simple quotient of every realization of $`I_\sigma(\gamma,\nu)`$ contains $`\tau`$.

**Lean declaration.** [`Upq.External.blockLowestInQuotient`](../../../lean/Upq/ParabolicParameters.lean#L66). [Printed type](../../../lean/verification/axiom-statements.txt#L46).

**Reference.** [Wong–Zhang, §2.1, Method II and the final remark of §2.2](https://arxiv.org/pdf/2401.15660v3#page=7) identify the distinguished
quotient for a dominant order. [Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32) and [Proposition 6.6(1)–(4)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=35) treat allowed parameters.
See the [discussion on p. 34](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=34), [Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51) and [induction in stages](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=63)
for the choice of parabolic, and [Sakellaridis, Theorem 10.5.2](https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=140) for the strictly dominant quotient.

**Justification.** [Lemma 7](Justification.md#quotients-on-chamber-walls) groups equal positive
exponents and absorbs the zero exponents into the residual unitary factor.
This yields a strictly dominant parameter for the coarser parabolic and
identifies its quotient on the chamber walls. Proposition 6.6(4) presupposes
admissibility of the parameter, which cannot be inferred from irreducibility
at zero alone.

### 10. The compact picture and regular rank-one integrals

**Assumption.** Fix [initial exponents](../../../lean/Upq/OppositionWord.lean#L17)
$`\nu_i=(u_i-v_i)/2`$ with integers $`u_i\geq v_i`$, a permutation $`\sigma`$
and arbitrary angular weights $`\gamma`$. For each realization of
$`I_\sigma(\gamma,\nu)`$ there is a common [compact picture](../../../lean/Upq/FlagIntertwiners.lean#L99)
for all real exponents and all permutations. It preserves the initial action
and evaluation $`e`$. Its positive definite compact invariant form is the [average](../../../lean/Upq/CompactIntegral.lean#L19)
of $`\overline{e(kx)}e(ky)`$ for a probability measure and pairs the actions
at $`\nu`$ and $`-\nu`$ contragrediently.

For all real exponents in every order there exist the following
[elementary intertwiners](../../../lean/Upq/FlagIntertwiners.lean#L113).

1. Changing the sign of a last exponent $`t\geq0`$ acts on the $`U(p)`$-fixed
   vectors by the [constant harmonic scalar](../../../lean/Upq/InducedActions.lean#L34)
   of a nonzero family satisfying the [two harmonic transitions](../../../lean/Upq/HarmonicTransition.lean#L27).
2. For adjacent exponents with difference $`t\geq0`$, interchange the factors.
   For either choice of labelling put $`d=|\gamma_i-\gamma_j|`$ and let
   $`I_l`$ be the [radial integral](../../../lean/Upq/FlagIntertwiners.lean#L27).
   There exist $`z_k>0`$ tending to $`t`$ and scalars $`c_k`$ such that
   [simultaneously for all $`l`$](../../../lean/Upq/FlagIntertwiners.lean#L65),
   $`c_k I_l(z_k)\to u_l`$, with some $`u_l\ne0`$. If evaluation on a
   [compact summand](../../../lean/Upq/CompactPicture.lean#L27) is represented by a
   weight vector of weight $`\gamma`$ with [eigenvalue](../../../lean/Upq/WeightSpectrum.lean#L11)
   $`l(d+l+1)`$ for $`E^*E`$, where $`E`$ is the [raising matrix unit](../../../lean/Upq/Exchange.lean#L48),
   then the intertwiner multiplies that evaluation by $`u_l`$.

**Lean declaration.** [`Upq.External.compactModel`](../../../lean/Upq/FlagIntertwiners.lean#L142). [Printed type](../../../lean/verification/axiom-statements.txt#L56).

**Reference.** [Vogan, Definition 4.1.11, (4.1.13)–(4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80)
for restriction to the compact group, and [Proposition 4.1.18](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=82)
for induction in stages.
[Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27),
Theorem 4.2(iii), (6.3), (6.6), Theorem 6.6 and Proposition 7.1(i), (iii)–(iv),
for continuation, the convergent integral, intertwining,
change of axes and adjoints of the unnormalized operators.
[Howe–Tan](https://arxiv.org/abs/math/9301214), §4, Lemma 4.1, for the unitary-group
harmonic transitions.
[Garrett](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf#page=3), §2, for
the $`\mathrm{SL}_2(\mathbb C)`$ integral.

**Justification.** [Lemma 8](Justification.md#the-two-axis-integral) takes $`z_k=t+1/(k+1)`$,
$`c_k=z_k+d/2`$. This identifies the coefficients on all strings, including
at singular parameters. The [last-axis calculation](Justification.md#the-last-axis-integral)
gives the harmonic transitions. Lean proves the [gamma recurrence](../../../lean/Upq/FlagIntertwiners.lean#L42)
and [passes to the limit](../../../lean/Upq/FlagIntertwiners.lean#L70) before composing the operators.

## Cohomological ranges and induction in stages

For a block parabolic $`P`$ with nilradical $`\mathfrak u`$, put
$`S_P=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$. Write $`\mathcal R_P^j`$
for [normalized right cohomological induction](Justification.md#normalization-and-the-three-ranges)
with the twist $`\det\mathfrak u`$. Concentration means vanishing in every degree
$`j\ne S_P`$.

### 11. Unitarity in the weakly fair range

**Assumption.** Let $`P`$ be $`\theta`$-stable and let $`Z`$ be a unitarizable determinant
line of differential $`\lambda`$. If $`\lambda+\rho(\mathfrak u)`$ is weakly
decreasing across blocks, then $`\mathcal R_P^{S_P} Z`$ is unitarizable.
The conclusion permits the zero module.

**Lean declaration.** [`Upq.Aq.External.weaklyFair`](../../../lean/Upq/Aq/WeaklyFair.lean#L126). [Printed type](../../../lean/verification/axiom-statements.txt#L59).

**Reference.** [Knapp–Vogan, Definition 0.52 and Theorem 0.53(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33) and [Theorem 0.54](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=34)
give the weakly fair condition, the middle-degree isomorphism and unitarity.

**Justification.** The Levi half-sum vanishes on the Levi center. Theorem 0.54 gives
positivity for left induction and Theorem 0.53(b) transports the form to
right induction. Lean computes the [root sum](../../../lean/Upq/Aq/WeaklyFair.lean#L42),
identifies the [weakly fair inequality](../../../lean/Upq/Aq/WeaklyFair.lean#L61) and
[applies the result to a presentation](../../../lean/Upq/Aq/WeaklyFair.lean#L134).

### 12. Cohomology of a character in the mediocre range

**Assumption.** For a block parabolic $`P`$ of the prescribed signature, let $`Z`$ have
determinant exponents $`\lambda_i`$ on blocks of sizes $`n_i`$. Suppose for all $`i<j`$ that

$$
\lambda_i-\lambda_j\geq-\max(n_i,n_j)-\sum_{i<k<j}n_k.
$$

Then $`\mathcal R_P^\bullet Z`$ is concentrated. Every nonzero module
isomorphic to $`\mathcal R_P^{S_P}Z`$ is an irreducible Harish–Chandra module.

**Lean declaration.** [`Upq.Aq.External.trapa`](../../../lean/Upq/Aq/Transitivity.lean#L89). [Printed type](../../../lean/verification/axiom-statements.txt#L65).

**Reference.** [Trapa, Definition 3.4 and Lemma 3.5(c)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=6) supply the hypothesis of [Theorem 3.1(b)(i),(iv)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5)
for left induction. For Hermitian duality and finite length see [Knapp–Vogan, Proposition 0.43(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=25) and [Theorems 0.44(b) and 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26).

**Justification.** For $`0\le j\le 2S_P`$, [Hermitian duality](Justification.md#normalization-and-the-three-ranges)
gives $`\mathcal R^j_P Z\simeq(\mathcal L_j Z)^h`$ since $`Z^h\simeq Z`$.
Finite length permits dualizing the simplicity assertion. Above $`2S_P`$
the relative cochains vanish. Lean proves the equivalence with
[admissible ordering](../../../lean/Upq/Aq/Transitivity.lean#L66).

### 13. Concentration, irreducibility and unitarity in the good range

**Assumption.** Let $`P`$ be $`\theta`$-stable and $`Z`$ an irreducible Harish–Chandra
module for its Levi satisfying the [integral central character condition](../../../lean/Upq/Aq/MiddleGood.lean#L25).
In particular the shifted coordinates $`f_i+(1-p-q)/2`$, $`f_i\in\mathbb Z`$,
decrease strictly from any earlier block to any later block. Then
$`\mathcal R_P^\bullet Z`$ is concentrated and $`\mathcal R_P^{S_P}Z`$ is
nonzero, irreducible and Harish–Chandra. It is unitarizable whenever $`Z`$ is.

**Lean declaration.** [`Upq.Aq.External.good_range`](../../../lean/Upq/Aq/RangeTheorems.lean#L21). [Printed type](../../../lean/verification/axiom-statements.txt#L74).

**Reference.** [Knapp–Vogan, Definition 0.49, Theorems 0.50(a),(b),(c′) and 0.51(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31) and [Theorem 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26)
give the good-range conclusions and finite length.

**Justification.** The central character condition tests the determinant-twisted module
in reverse block order. The [determinant](../../../lean/Upq/Aq/RootGrading.lean#L74)
adds $`2\rho(\mathfrak u)`$ and the ambient half-sum contributes
$`\rho_{\mathfrak l}-\rho(\mathfrak u)`$. Thus the [shifted coordinates](../../../lean/Upq/Aq/ScalarTwist.lean#L22)
test the ordinary Levi character plus $`\rho(\mathfrak u)`$, by
[Lemma 9](Justification.md#normalization-and-the-three-ranges).
Theorem 0.50(b) transfers unitarity to right induction. Lean verifies
[the inequalities for the enlargement](../../../lean/Upq/Aq/MiddleGood.lean).

### 14. Concentrated inner cohomology and induction in stages

**Assumption.** Let $`P`$ refine one block of $`Q`$ by $`R`$, with
[compatible roots, projections, determinant lines and twists](../../../lean/Upq/Aq/Transitivity.lean#L20).
The exponent of the refined block in $`Q`$ is zero. Let $`Z,W`$ be the
respective determinant lines for $`P,R`$. Suppose $`\mathcal R_R^\bullet W`$
is concentrated and $`X\simeq\mathcal R_R^{S_R}W`$. For every
[product](../../../lean/Upq/Aq/Extension.lean#L38) $`V`$ of $`X`$ on this block with
the unchanged characters on the other blocks,

$$
\mathcal R_P^{S_P}Z\simeq\mathcal R_Q^{S_Q} V.
$$

**Lean declaration.** [`Upq.Aq.External.inductionInStages`](../../../lean/Upq/Aq/Transitivity.lean#L104). [Printed type](../../../lean/verification/axiom-statements.txt#L86).

**Reference.** [Vogan, *Representations of Real Reductive Lie Groups*, Proposition 6.3.6, pp. 351–353](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187) gives the spectral sequence for right induction in stages.

**Justification.** The top exterior power of the fine nilradical factors as the product
of the two twists. Only row $`b=S_R`$ survives in the spectral sequence,
so total degree $`S_P=S_Q+S_R`$ has just one term. No outer range hypothesis
is needed. Lean [verifies compatibility](../../../lean/Upq/Aq/Transitivity.lean#L46)
for the refinement used here.

## Langlands parameters and block recovery

A [block datum](Justification.md#the-block-labels) specifies row sizes, contents,
shapes, orientations and exponents. A valid multiset of blocks
[labels](../../../lean/Upq/Aq/Parameters.lean#L27) a module if its prescribed compact type
is a lowest type and the module is a subquotient of the prescribed
middle-degree induction from the block principal series.

### 15. Block data for a simple module of real infinitesimal character

**Assumption.** For every irreducible Harish–Chandra module $`X`$ of real infinitesimal
character there exists a [valid ordered datum](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockData.lean#L137)
giving a lowest type of $`X`$, an infinitesimal character of $`X`$ up to permutation
and the [induced series](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L235)
in which $`X`$ occurs as a subquotient. Each exponent $`t`$ in a block of
content $`c`$ contributes $`c+t,c-t`$ to that character. Each unmatched position
contributes $`c`$.

**Lean declaration.** [`Upq.Aq.External.classification`](../../../lean/Upq/Aq/BlockWitness.lean#L76). [Printed type](../../../lean/verification/axiom-statements.txt#L99).

**Reference.** [Wong–Zhang, Definitions 2.1–2.2, Theorem 2.3 and Example 2.4](https://arxiv.org/pdf/2401.15660v3#page=3) give the compact and tempered
correspondences. The general parametrization is in [§2.2, Definition 2.5, Method I and the paragraph before Example 2.6](https://arxiv.org/pdf/2401.15660v3#page=6). See [Knapp–Vogan, Proposition 0.48](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31) for the
infinitesimal character of cohomological induction.

**Justification.** [Method I](Justification.md#the-block-labels) subtracts $`\rho(\mathfrak u)`$
from the contents in the Levi. Induction restores that shift. Lean proves
[validity after forgetting the order](../../../lean/Upq/Aq/BlockWitness.lean#L51) and
[comparison with a prescribed integral spectrum](../../../lean/Upq/Aq/BlockWitness.lean#L84).
The inducing representation may have dimension greater than one.

### 16. Real induction from the block parameters

**Assumption.** Let $`D`$ label an irreducible Harish–Chandra module $`X`$ for
$`U(p,q)`$, where $`p=q+h`$. Suppose $`D`$ has no parallelograms, every
lower position is paired, and the unpaired upper contents form $`\rho_h`$.
Let $`(\gamma_i,\nu_i)`$ enumerate the [pairs](../../../lean/Upq/Aq/Saturation.lean#L25)
$`(2c,t)`$ of doubled content and exponent, with $`\gamma`$ weakly decreasing,
$`\nu_i\ge0`$ and $`\nu\circ\sigma`$ weakly decreasing. Then $`X`$ is a
subquotient of every realization of [the principal series](#5-existence-of-the-normalized-principal-series)
$`I_\sigma(\gamma,\nu)`$, including every order among equal exponents.

**Lean declaration.** [`Upq.Aq.External.methodII`](../../../lean/Upq/Aq/LargeFlag.lean#L21). [Printed type](../../../lean/verification/axiom-statements.txt#L108).

**Reference.** [Wong–Zhang, §2.1, Method II, steps (i) and (iii)](https://arxiv.org/pdf/2401.15660v3#page=5) and [§2.2, Method II and the paragraph before Example 2.6](https://arxiv.org/pdf/2401.15660v3#page=7) describe real
induction and the constituent selected by its lowest type.

**Justification.** Each pair gives the character $`(z/|z|)^{2c}|z|^{2t}`$. The residual
highest weight is $`\rho_h-\rho_h=0`$. The [lowest type identifies the
same constituent](Justification.md#the-block-labels) in both constructions.
Lean proves the [constraints on unpaired entries](../../../lean/Upq/Aq/Saturation.lean)
and the [passage to a quotient](../../../lean/Upq/Aq/LargeFlag.lean#L47).

### 17. Equality of the designated real Langlands parameters

**Assumption.** Suppose $`D,E`$ label irreducible Harish–Chandra modules $`X,Y`$ for the
same pair. For each datum form [two multisets](../../../lean/Upq/Aq/RestoreLabels.lean#L21).

1. Record $`(2c,t)`$ once for each strictly positive exponent $`t`$ in a block
   of content $`c`$.
2. For each recorded pair delete one position in each row of its block.
   Discard empty blocks. Keep each remaining block with its new row sizes,
   original content, shape and orientation, and all exponents zero.

Then $`X\simeq Y`$ if and only if the first multisets agree and the second
multisets agree.

**Lean declaration.** [`Upq.Aq.External.langlands`](../../../lean/Upq/Aq/RestoreLabels.lean#L67). [Printed type](../../../lean/verification/axiom-statements.txt#L123).

**Reference.** [Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32) classifies by Langlands triples.
[Wong–Zhang, Theorem 2.3](https://arxiv.org/pdf/2401.15660v3#page=3) and [§§2.1–2.2, Method II](https://arxiv.org/pdf/2401.15660v3#page=6) identify the residual tempered representation.
[Wong, end of Example 4.9, p. 14, before Definition 4.10](https://arxiv.org/pdf/2210.08684#page=14) gives the rule for changing orientations.

**Justification.** [Lemma 10](Justification.md#orientation-and-the-two-multisets)
reconstructs the parameters modulo the allowed changes. A parallelogram loses
its orientation only when it disappears. Lean proves [validity of the residual
blocks](../../../lean/Upq/Aq/RestoreLabels.lean#L45) and [cancellation of common factors](../../../lean/Upq/Aq/RestoreLabels.lean#L57).

### 18. Induction from three separated consecutive parts of a block datum

**Assumption.** Let $`N=p+q>0`$ and $`m,M`$ be positive integers. Let $`D`$ label an
irreducible Harish–Chandra module $`X`$ for $`U(p,q)`$. Suppose its signed
coordinates form $`L+(1-N)/2`$ for a [multiset of integers](../../../lean/Upq/Aq/Parameters.lean#L33)
$`L`$ satisfying $`-M<x<M+N-1`$ for every $`x\in L`$. Take labels for
$`\det^M`$ and $`\det^{-M}`$ on the two outer $`U(m)`$ factors.
Add $`N+m`$ and $`-(N+m)`$, respectively, to their doubled contents.
Assume the three resulting parts, with $`D`$ in the middle, form a valid
datum with strictly decreasing contents between parts. If the [normalized
right induction](../../../lean/Upq/Aq/Extension.lean#L70) of
$`\det^M\boxtimes X\boxtimes\det^{-M}`$ to $`U(p,q+2m)`$ in middle degree
is irreducible, it has a simple Harish–Chandra subquotient with this full
datum, including the exponents and residual orientations.

**Lean declaration.** [`Upq.Aq.External.separatedPartition`](../../../lean/Upq/Aq/Recovery.lean#L25). [Printed type](../../../lean/verification/axiom-statements.txt#L130).

**Reference.** [Salamanca-Riba–Vogan, (2.3a)–(2.3h)](https://math.mit.edu/~dav/unitAMrev.pdf#page=17) and [Theorem 2.13(a)–(b)](https://math.mit.edu/~dav/unitAMrev.pdf#page=18) identify the
distinguished subquotient of left induction by lowest types. See [Salamanca-Riba–Vogan, Proposition 2.8 and Theorems 2.9 and 2.13](https://math.mit.edu/~dav/unitAMrev.pdf#page=15) for the
lowest types, [Knapp–Vogan, Theorem 0.50(a),(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31) for the middle-degree isomorphism and [Vogan, Proposition 6.3.6](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187) for induction in stages.

**Justification.** The [root count](dependence.md#the-shift-in-entry-18) distinguishes
the outer shift from the inner shift after [Wong–Zhang, §2.3, (7)](https://arxiv.org/pdf/2401.15660v3#page=8). The gaps give the strict
good range. [Lemma 11](Justification.md#restoring-the-three-parts) uses
induction in stages to recover the full parameters in right induction.
The lowest type alone would be insufficient. Lean proves [separation and
restoration](../../../lean/Upq/Aq/RestoreLabels.lean#L157) and [passes from the
subquotient to an isomorphism](../../../lean/Upq/Aq/Recovery.lean#L37).

## Euler classes and tensor identities

Write $`[A]`$ for the class of a finite-length module, with composition
multiplicities, and $`K_L=K\cap L`$ for the compact Levi subgroup. Put
$`U_c=\mathfrak u\cap\mathfrak k`$ and $`U_n=\mathfrak u\cap\mathfrak p`$.
The [centered Euler class](../../../lean/Upq/Aq/CenteredClass.lean#L95) is the finite sum
$`\mathcal E_P(Z)=\sum_j(-1)^{j+S_P}[\mathcal R_P^jZ]`$.

### 19. Compact Euler multiplicity for a finite family of mixed rectangles

**Assumption.** Let $`\mathcal R_P^\bullet Z`$ be concentrated with
$`Y\simeq\mathcal R_P^{S_P}Z`$ Harish–Chandra. The [coefficient](../../../lean/Upq/Aq/CompactEuler.lean#L144)
$`Z`$ is a determinant character, possibly tensored with a Harish–Chandra
module on one distinguished block, with no simplicity requirement.

A mixed rectangle joins an upper row and a lower row in different blocks.
Take any [nonempty finite list](../../../lean/Upq/Aq/CompactEuler.lean#L222) without
repetition covering all nonzero rectangles. Zero-dimensional rectangles
are allowed. Each row outside the distinguished block meets at most one
rectangle. For every simple compact type $`F`$ there exist irreducible compact Levi
characters $`\chi_i`$ and integers $`c_i`$ giving the [finite expansion](../../../lean/Upq/Aq/Blattner.lean#L160)

$$
 \mathrm{ch}(F|_{K_L})\sum_j(-1)^j\mathrm{ch}(\bigwedge^j U_c^*)
 =\sum_i c_i\chi_i,\qquad
 [Y:F]_K=\sum_i c_i m_i .
$$

Here $`[Y:F]_K`$ denotes compact multiplicity. The [prescribed sum](../../../lean/Upq/Aq/CompactEuler.lean#L354)
$`m_i`$ is the coefficient of $`\chi_i`$ in the Cauchy expansion of
$`Z|_{K_L}\otimes\det U_n\otimes\mathrm{Sym}\,U_n`$, using dual Schur factors
at the later ends of the rectangles.

**Lean declaration.** [`Upq.Aq.External.blattnerCauchy`](../../../lean/Upq/Aq/CompactEuler.lean#L437). [Printed type](../../../lean/verification/axiom-statements.txt#L150).

**Reference.** [Vogan, *Representations of Real Reductive Lie Groups*, Theorem 6.3.12, pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190) gives the Euler equality for
a finite-length coefficient. [Macdonald, Chapter I, §4, (4.3)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf) gives the Cauchy identity. [Wong–Zhang, (24)](https://arxiv.org/html/2401.15660v3) treats
the special case of a character.

**Justification.** [Lemma 12](Justification.md#euler-classes-and-finite-characters) replaces
alternating compact cohomology by cochains. Concentration leaves the
positive sign in degree $`S_P`$. Lean proves the [determinant shifts](../../../lean/Upq/Aq/CompactEuler.lean#L238)
and [tensor contraction](../../../lean/Upq/Aq/CompactEuler.lean#L199). Each rectangle has
an endpoint outside the distinguished block. Its label [determines the
partition](../../../lean/Upq/Aq/CompactEuler.lean#L305), giving [finite support](../../../lean/Upq/Aq/CompactEuler.lean#L340)
and the [two-rectangle formula](../../../lean/Upq/Aq/CompactEuler.lean#L450).

### 20. The Euler operation on the inducing side

**Assumption.** For each algebraic pair there exist an [Euler operation](../../../lean/Upq/Aq/LeviTensor.lean#L384)
$`V`$ on integral block coordinates and [exterior tensor operations](../../../lean/Upq/Aq/ExteriorTensor.lean#L80)
$`T_m^\pm`$ on composition classes. The latter tensor with the exterior powers
of the defining representation or its dual. The following properties are required.

1. On the coordinates of a determinant line $`Z`$, $`V`$ gives $`\mathcal E_P(Z)`$.
   On a regular arrangement $`x`$ (distinct entries within each block), every
   simple class with nonzero coefficient in $`V(x)`$ has infinitesimal character
   $`x+(1-p-q)/2`$ up to permutation.
2. For each choice of blocks and orders within blocks, there exist a parabolic
   $`P`$, an additive map $`E`$ on the integral group algebra of weights and
   [functions](../../../lean/Upq/Aq/LeviTensor.lean#L352) $`C,D`$ on Levi and ambient modules.
   For each regular $`x`$ in that chamber, the alternating Levi numerator
   $`A_x`$ is $`C(Z)`$ for some finite-dimensional $`Z`$ and $`E(A_x)=V(x)`$.
   Every finite-dimensional $`Z`$ satisfies $`E(C(Z))=\mathcal E_P(Z)`$.
3. For finite-dimensional $`Z,W`$ on the Levi and ambient group, normalized
   coinduction of $`Z`$ tensored with the [restricted dual](../../../lean/Upq/Aq/LeviTensor.lean#L204)
   $`W^*`$ has a [finite filtration](../../../lean/Upq/Aq/LeviTensor.lean#L256) by normalized
   coinductions of finite-dimensional $`Z_i`$ with $`\sum_i C(Z_i)=C(Z)D(W)`$.
   For either sign and each $`m`$ there is such a $`W`$ whose dual realizes
   $`T_m^\pm`$ on composition series and whose $`D(W)`$ is the corresponding
   exterior character.
4. For an exact sequence $`0\to Y\to X\to Z\to0`$, suppose the derived
   Zuckerman modules of $`X,Z`$ have finite length and vanish above $`n`$.
   Those of $`Y`$ have finite length and vanish above $`n+1`$. Writing
   $`B_j,A_j,C_j`$ for the classes in degree $`j`$ of $`Y,X,Z`$, respectively,
   there exist [classes](../../../lean/Upq/Aq/LeviTensor.lean#L272) $`D_j`$ satisfying
   $`D_0=D_{n+2}=0`$ and $`B_j+C_j=A_j+D_j+D_{j+1}`$ for all $`j`$.

**Lean declaration.** [`Upq.Aq.Pf.External.cohomologicalEuler`](../../../lean/Upq/Aq/LeviTensor.lean#L478). [Printed type](../../../lean/verification/axiom-statements.txt#L168).

**Reference.** [Vogan, Definition 7.2.8 and Lemma 7.2.9(a)–(b), pp. 444–445](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=234) give the tensor
identity on classes. For the ingredients see [Lemma 6.1.22 and (6.1.23), p. 313](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=168) (coinduction),
[Lemma 6.2.12, pp. 332–333](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=178) (exact sequence) and [Lemmas 7.2.2(b)–(c) and 7.2.3(b), pp. 437–440](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=230) (tensoring and filtrations).
[Knapp–Vogan, Theorem 0.46(a)–(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26) and [Proposition 0.48](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31) give finite length and infinitesimal characters.
See also [Stacks, Lemma 13.20.4(1)](https://stacks.math.columbia.edu/tag/0156), [Etingof–Gelaki–Nikshych–Ostrik, Theorem 1.5.4](https://pages.uoregon.edu/vostrik/book/surv-205.pdf#page=22) and [Macdonald, Chapter I, §5, (5.17)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=84).

**Justification.** The [construction](Justification.md#the-inducing-character) takes $`C(Z)`$
to be the shifted Weyl numerator and $`D(W)`$ the character of $`W^*|_L`$.
Filtering by block grades gives (3). Connecting images give the classes in
(4). Lean uses the [derived projection formula](../../../lean/vendor/FPP/ClassicalFPP/ZuckermanTensorProjection.lean#L93)
[in each degree](../../../lean/Upq/Aq/LeviTensor.lean#L229) and [cancels the connecting
classes](../../../lean/Upq/Aq/LeviTensor.lean#L286). [Additivity](../../../lean/Upq/Aq/LeviTensor.lean#L326)
then gives the [tensor identity on numerators](../../../lean/Upq/Aq/LeviTensor.lean#L372)
and [expansion for both signs](../../../lean/Upq/Aq/LeviTensor.lean#L424).

### 21. Compact Euler characters

**Assumption.** Fix the Euler classes $`V`$ of entry 20. The [dual Weyl identity](../../../lean/Upq/Aq/EulerTrace.lean#L131)
holds for every decreasing upper weight. For every regular arrangement
$`x`$ in blocks of signature $`(r_i,s_i)`$ there exist a permutation within
blocks and a [Levi character](../../../lean/Upq/Aq/WeylRefinement.lean#L51) satisfying
the Weyl numerator identity. This choice works for every compact test $`F`$.

Let $`P_n(F,x)`$ denote the [finite compact pairing](../../../lean/Upq/Aq/EulerTrace.lean#L614)
using this character, with each mixed root $`\alpha`$ contributing
$`\sum_{k=1}^n e^{k\alpha}`$. For every test and every linear functional
taking value one on the constant monomial and zero on all others, the
[resulting constant term](../../../lean/Upq/Aq/EulerTrace.lean#L642) satisfies, for
all sufficiently large $`n`$,

$$
 P_n(F,x)=\left(\prod_i r_i!\,s_i!\right)[V(x):F]_K .
$$

**Lean declaration.** [`Upq.Aq.Pf.External.compactCharacter`](../../../lean/Upq/Aq/CompactTests.lean#L118). [Printed type](../../../lean/verification/axiom-statements.txt#L170).

**Reference.** [Vogan, Theorem 6.3.12 and the grading element in (6.3.13), pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190),
[Etingof, Theorem 26.4](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=141)
and [Conrad–Landesman, Theorem 15.3](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=66)
give the generalized Blattner, Weyl character and Weyl integration formulas.

**Justification.** [Grade block $`i`$ by $`-i`$](Justification.md#the-compact-formula).
Each mixed root has positive grade, so the largest absolute grade of the
remaining finite product bounds every contributing exponent. This gives
stabilization for each fixed test. Weyl integration supplies the
[order of the compact Levi Weyl group](../../../lean/Upq/Aq/CompactFormula.lean#L47).
Lean proves the [finite integral identity](../../../lean/Upq/Aq/EulerTrace.lean#L620)
and [passes to the limit](../../../lean/Upq/Aq/EulerTrace.lean#L574) to obtain the
[compact trace](../../../lean/Upq/Aq/EulerTrace.lean#L659).

### 22. Normalized real induction

**Assumption.** For each algebraic pair and **every** [exterior tensor operation](../../../lean/Upq/Aq/ExteriorTensor.lean#L80)
$`T`$ there exists a [real induction operation](../../../lean/Upq/Aq/RealEuler.lean#L47)
with values in composition classes. For $`p=q+h`$, each order $`\sigma`$ of the paired
axes and integral labels $`x_i^+,x_i^-,x_j^0`$, use the [parameters](../../../lean/Upq/Aq/PrincipalTensor.lean#L41)

$$
 \gamma_i=x_i^++x_i^-+1-p-q,\qquad
 \nu_i=(x_i^+-x_i^-)/2,\qquad
 \lambda_j=x_j^0-(p-1-j)\quad(0\le j<h).
$$

For each order there is an additive map $`E`$ on the integral group algebra
of weights. For every weakly decreasing $`\lambda`$ let $`A_x`$ denote the
numerator alternating over the residual positions.

1. The assigned class is $`E(A_x)`$. Its infinitesimal support is contained in
   $`x+(1-p-q)/2`$ up to permutation. For each $`m`$,
   $`T_m^+ E(A_x)=E(A_x\,\mathrm{ch}(\bigwedge^m\mathbb C^{p+q}))`$.
2. Nonzero compact multiplicity implies a nonzero
   [intertwining map](../../../lean/Upq/Aq/TorusRestriction.lean#L27) from the compact
   type to the inducing representation on the compact Levi.
3. If $`\lambda=0`$, the class records the composition factors of every
   realization of $`I_\sigma(\gamma,\nu)`$, with no sign or ordering
   restriction on $`\nu`$.

**Lean declaration.** [`Upq.Aq.Pf.External.principalCharacter`](../../../lean/Upq/Aq/CompactTests.lean#L123). [Printed type](../../../lean/verification/axiom-statements.txt#L172).

**Reference.** [Vogan, Lemma 4.5.2(a)–(b), pp. 206–207](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=112) gives the tensor filtration.
See [Definition 4.1.11 and (4.1.13)–(4.1.15), pp. 142–145](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80) for compact restriction, [Lemma 4.1.16, p. 146](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=82) for the infinitesimal character,
[Etingof, Theorem 35.6](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=191) for Peter–Weyl and [Vogan, Lemma 3.2, especially (2)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-exposition-of-salamanca-vogan.pdf#page=8) for finite length. [Vogan, Corollary 7.2.10, pp. 445–446](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=234) concerns the resulting coherent families.

**Justification.** The [real induction calculation](Justification.md#the-real-formula) gives
the common shift in (1). Evaluation gives (2), and [Lemma 6](Justification.md#the-ordinary-principal-series)
identifies the modules in (3). [Connectedness](../../../lean/Upq/Connected.lean#L58)
and Jordan–Hölder identify the exterior action on classes. Lean proves the
[residual wall calculation](../../../lean/Upq/Aq/RealEuler.lean#L72) and
[exterior expansion](../../../lean/Upq/Aq/RealEuler.lean#L89), then [specializes to
the action of entry 20](../../../lean/Upq/Aq/CompactTests.lean#L126).

## External bibliography

- [On Some Conjectures of the Unitary Dual of U(p,q)](https://arxiv.org/pdf/2210.08684). K. D. Wong, arXiv:2210.08684v3, Algorithm 2.3, Theorem 2.4, Proposition 4.5, Definition 4.7 and the end of Example 4.9.
- [Smooth Fréchet Globalizations of Harish-Chandra Modules](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf#page=45). J. Bernstein and B. Krötz, Theorem 10.6 and §10.4.
- [The Langlands classification](https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=140). Y. Sakellaridis, notes on automorphic representations, Definition 10.5.1 and Theorem 10.5.2.
- [Real Geometric Invariant Theory and Ricci Soliton Metrics on Two-step Nilmanifolds](https://math.ou.edu/~mjablonski/math/Jablonski-Thesis_main-04-10-2008.pdf#page=61). M. Jablonski, dissertation, Lemma 4.18.
- [A Langlands classification for unitary representations](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-exposition-of-salamanca-vogan.pdf#page=8). D. A. Vogan, Jr., Advanced Studies in Pure Mathematics 26, §3, Lemma 3.2.
- [Right derived functors and injective resolutions](https://stacks.math.columbia.edu/tag/0156). The Stacks Project, Chapter 13, Lemma 13.20.4(1).
- [Tensor Categories](https://pages.uoregon.edu/vostrik/book/surv-205.pdf#page=22). P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, Mathematical Surveys and Monographs 205, 2015, Theorem 1.5.4.
- [Functions on Symmetric Spaces and Oscillator Representation](https://www.math.lsu.edu/~hongyu/pub/fun_thetaf.pdf). H. He, equation (1) and p. 11.
- [Gaussian Quantum Information](https://arxiv.org/pdf/1110.3234#page=8). C. Weedbrook et al., equations (40)–(41).
- [Representations of Real Reductive Lie Groups](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf). D. A. Vogan, Jr., Progress in Mathematics 15, Birkhäuser, 1981. See §§4.1, 4.5, 6.1–6.3 and 7.2.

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
- [The Unitary Dual of U(n,2)](https://doi.org/10.1093/imrn/rnae097). K. D. Wong and H. Zhang, International Mathematics Research Notices 2024, 10678–10707. The references to §2 use the authors’ [version 3](https://arxiv.org/pdf/2401.15660v3).
- [Discrete series representations and K multiplicities for U(p,q). User’s guide](https://webusers.imj-prg.fr/~michele.vergne/publications/discreteseries.pdf). V. Baldoni and M. Vergne, §2.2, equation (1), and §4.1.
- [A Proof of Blattner’s Conjecture](https://doi.org/10.1007/BF01404112). H. Hecht and W. Schmid, Inventiones Mathematicae 31 (1975), 129–154.
- [Unitary Representations of Real Reductive Groups](https://math.mit.edu/~dav/hermitianFormsSMF.pdf). J. Adams, M. van Leeuwen, P. Trapa and D. A. Vogan, Jr., Astérisque 417 (2020).
- [Homogeneous Functions on Light Cones: The Infinitesimal Structure of Some Degenerate Principal Series Representations](https://arxiv.org/abs/math/9301214). R. Howe and E.-C. Tan, Bulletin of the American Mathematical Society 28 (1993), 1–74.
- [Intertwinings among Principal Series of SL₂(C)](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf). P. Garrett, notes dated 17 July 2014.
- [Cohomological Induction and Unitary Representations](https://www.math.stonybrook.edu/~aknapp/books/kv.html). A. W. Knapp and D. A. Vogan, Jr., Princeton Mathematical Series 45, 1995.
- [Annihilators and Associated Varieties of A_q(λ) Modules for U(p,q)](https://www.math.utah.edu/~ptrapa/newestaql.pdf). P. E. Trapa, [Compositio Mathematica 129 (2001), 1–45](https://doi.org/10.1023/A:1013115223377).
- [Math 210C. Compact Lie Groups](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf). B. Conrad and A. Landesman, Stanford lecture notes.
- [On the Classification of Unitary Representations of Reductive Lie Groups](https://math.mit.edu/~dav/unitAMrev.pdf). S. A. Salamanca-Riba and D. A. Vogan, Jr., Annals of Mathematics 148 (1998), 1067–1133.
