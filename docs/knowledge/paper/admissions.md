# Assumptions and references

Each of the 14 entries states one project axiom. The [dependency table](dependence.md#which-assumptions-are-used)
records which assumptions each theorem uses. The [mathematical deductions](Justification.md)
give the specializations of the cited results that remain outside Lean.

| Result | Project axioms used |
| --- | ---: |
| [Theorem 1.1](../../../lean/Upq/Main.lean) | 6 |
| [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), each of its eight forms | 13 |
| [Corollary 1.4](../../../lean/Upq.lean) | 14 |

The two theorems share five assumptions. The [counts](../../../lean/verification/dependencies.txt)
exclude the logical axioms `propext`, `Classical.choice` and `Quot.sound`.

## Contents

- [The algebraic pair](#the-algebraic-pair)
- [Ordinary theta correspondence](#ordinary-theta-correspondence)
- [Normalized real parabolic induction](#normalized-real-parabolic-induction)
- [Cohomological ranges and induction in stages](#cohomological-ranges-and-induction-in-stages)
- [Langlands parameters and block recovery](#langlands-parameters-and-block-recovery)
- [Euler classes and compact multiplicities](#euler-classes-and-compact-multiplicities)
- [External bibliography](#external-bibliography)

## The algebraic pair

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

**Justification.** The block diagonal subgroup $`K=U(p)\times U(q)`$ is maximal compact
by [Kobayashi, §2.3, p. 22](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/18-Memoirs92.pdf#page=26) and [Knapp, Proposition 7.19(a), p. 448](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=466). [Lemmas 1–2](Justification.md#the-algebraic-pair) also give its complexification and separation by real
points. The compact types follow from [Etingof, Theorem 25.17](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=138) and [§27.3](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=147). The off-diagonal blocks
give the two rational actions. The trivial module suffices for the
auxiliary assignment. [Entry 9](#9-block-data-for-a-simple-module-of-real-infinitesimal-character) relates the block data to a prescribed module.

## Ordinary theta correspondence

### 2. Ordinary oscillator realizations and the integral on tensors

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

**Lean declaration.** [`Upq.External.ordinaryFock`](../../../lean/Upq/OscillatorResults.lean#L191). [Printed type](../../../lean/verification/axiom-statements.txt#L2).

**Justification.** For the polynomial oscillator representation $`\mathcal P`$ of
[Folland](https://press.princeton.edu/books/ebook/9781400882427/harmonic-analysis-in-phase-space-pdf), Chapter 4, [Lemma 3](Justification.md#harmonic-evaluation) takes $`B=\mathcal P\otimes X^\vee`$, $`P=B^{U(p)\times U(q)}`$
and $`Q`$ the quotient by the infinitesimal action. In this realization the inclusion in (5) holds with equality. For (2), put $`\pi=Q|_P`$. The dual of the restriction of $`\pi`$
to $`P_\eta^0`$ is identified with restriction to the harmonic generators in the compact spectrum calculation
of [Loke–Ma, §1 and Proposition 2.1, (7)–(9)](https://arxiv.org/pdf/1302.1031#page=7). Lean uses [injectivity of the dual map](../../../lean/Upq/SeeSaw.lean#L32) to obtain surjectivity
on highest weight spaces. For the joint harmonics in (1) and the two
quotient assertions in (3), see [Paul](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=4), Lemma 2.5 and Theorems 2.2(2) and 2.11.

For (4), [Lemma 5](Justification.md#adding-opposite-columns) computes the coefficient of the two new columns using
the vacuum coefficient in [Weedbrook et al., (40)–(41)](https://arxiv.org/pdf/1110.3234#page=8) and [He, (1) and the Cartan determinant calculation on p. 11](https://www.math.lsu.edu/~hongyu/pub/fun_thetaf.pdf#page=11). Lean derives the [factor](../../../lean/Upq/OscillatorResults.lean#L53)
$`\prod_i\cosh(t_i)^{-2}`$ from the recurrence.

For (5), [Lemma 4](Justification.md#convergence-for-hermitian-sources) verifies the convergence condition of [Sun–Zhu](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf#page=5), Definition 2.2,
with one threshold and measure for all sufficiently large ranks, even
when $`X`$ is nonunitary. Equations (2.1)–(2.2) give the integral pairing.
Equation (2.3) takes the quotient by its left kernel. Here Lean [descends the form](../../../lean/Upq/OscillatorResults.lean#L170) to
$`B/\ker Q`$ using only $`\ker Q\subseteq\mathrm{rad}\,H`$.
The [orthogonal sum](../../../lean/Upq/OscillatorResults.lean#L129), vacuum factor and [common finite measure](../../../lean/Upq/OscillatorResults.lean#L203) then give the [limit of forms](../../../lean/Upq/OscillatorLimit.lean#L57) and [transfer of signs](../../../lean/Upq/StableSigns.lean#L28) in Lean.

## Normalized real parabolic induction

### 3. The compact picture and elementary intertwining operators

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

**Assumption.** For every such pair of ranks and every $`\gamma`$ there are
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

**Lean declaration.** [`Upq.External.compactModel`](../../../lean/Upq/FlagIntertwiners.lean#L156). [Printed type](../../../lean/verification/axiom-statements.txt#L14).

**Justification.** Restriction to the compact group and induction in stages
give this realization by [Vogan, Proposition 4.1.12 and (4.1.13)–(4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80)
and [Proposition 4.1.18](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=82).
[Lemma 6](Justification.md#the-ordinary-principal-series) verifies the two evaluation laws and the normalization. For the unnormalized operators, [Knapp–Stein](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf#page=27), Theorem 4.2(iii),
(6.3), (6.6), Theorem 6.6 and Proposition 7.1(i), (iii)–(iv), give the
convergent integral, continuation, intertwining, change of axes and adjoints.
The [last-axis calculation](Justification.md#the-last-axis-integral) uses the harmonic transitions of [Howe–Tan](https://arxiv.org/abs/math/9301214), §4, Lemma 4.1.
For the $`\mathrm{SL}_2(\mathbb C)`$ integral of [Garrett](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf#page=3), §2, [Lemma 8](Justification.md#the-two-axis-integral) takes
$`z_k=t+1/(k+1)`$ and $`c_k=z_k+d/2`$ simultaneously for all strings.
Lean [obtains each individual realization](../../../lean/Upq/FlagIntertwiners.lean#L160), proves the [gamma recurrence](../../../lean/Upq/FlagIntertwiners.lean#L34) and [passes to the limit](../../../lean/Upq/FlagIntertwiners.lean#L62) before composing the operators.

### 4. Generation by the lowest compact types

**Assumption.** Let $`I=I_\sigma(\gamma,\nu)`$ be any realization satisfying
the two evaluation laws in entry 3. Suppose all exponents are nonnegative and $`\nu\circ\sigma`$ is weakly decreasing.
A [lowest compact type](../../../lean/Upq/Statement.lean#L106) minimizes
$`\|\mu+2\rho_K\|^2`$ among the occurring highest weights $`\mu`$, where
$`\rho_K=(\rho_p,\rho_n)`$. Every subspace of $`I`$ invariant under the
complexified Lie algebra and containing all the highest weight spaces
of these lowest types equals $`I`$.

**Lean declaration.** [`Upq.External.standardGeneration`](../../../lean/Upq/ParabolicParameters.lean#L14). [Printed type](../../../lean/verification/axiom-statements.txt#L16).

**Justification.** [Adams–van Leeuwen–Trapa–Vogan, Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51)
decomposes a weak standard module into Langlands standard modules.
[Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=35)
places their lowest types in their irreducible quotients. To compare
the minima on the walls, [Lemma 7](Justification.md#quotients-on-chamber-walls)
uses Knapp, *Representation Theory of Semisimple Groups*, Theorem 15.9,
as applied in [Afgoustidis, proof of Lemma 4.2](https://arxiv.org/pdf/1510.02650#page=10).
For decreasing $`\gamma`$ with $`|\gamma_i|\leq p-n`$, Lean proves that
$`(0^p,\gamma)`$ is the [unique lowest type](../../../lean/Upq/PrincipalQuotient.lean#L32)
and [occurs in every simple quotient](../../../lean/Upq/PrincipalQuotient.lean#L42).

## Cohomological ranges and induction in stages

For a block parabolic $`P`$ with nilradical $`\mathfrak u`$, put
$`S_P=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$. Write $`\mathcal R_P^j`$
for [normalized right cohomological induction](Justification.md#normalization-and-the-three-ranges)
with the twist $`\det\mathfrak u`$. Concentration means vanishing in every degree
$`j\ne S_P`$.

### 5. Unitarity in the weakly fair range

**Assumption.** Let $`P`$ be $`\theta`$-stable and let $`Z`$ be a unitarizable determinant
line of differential $`\lambda`$. If $`\lambda+\rho(\mathfrak u)`$ is weakly
decreasing across blocks, then $`\mathcal R_P^{S_P} Z`$ is unitarizable.
The conclusion permits the zero module.

**Lean declaration.** [`Upq.Aq.External.weaklyFair`](../../../lean/Upq/Aq/WeaklyFair.lean#L126). [Printed type](../../../lean/verification/axiom-statements.txt#L22).

**Justification.** The Levi half-sum vanishes on the Levi center, so the inequality is
the weakly fair condition of [Knapp–Vogan, Definition 0.52](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33). [Theorem 0.54](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=34) gives positivity for left induction.
The middle-degree isomorphism of [Theorem 0.53(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33) transports the form to
right induction. Lean computes the [root sum](../../../lean/Upq/Aq/WeaklyFair.lean#L42), identifies the [weakly fair inequality](../../../lean/Upq/Aq/WeaklyFair.lean#L61) and [applies the result to a presentation](../../../lean/Upq/Aq/WeaklyFair.lean#L134).

### 6. Cohomology of a character in the mediocre range

**Assumption.** For a block parabolic $`P`$ of the prescribed signature, let $`Z`$ have
determinant exponents $`\lambda_i`$ on blocks of sizes $`n_i`$. Suppose for all $`i<j`$ that

$$
\lambda_i-\lambda_j\geq-\max(n_i,n_j)-\sum_{i<k<j}n_k.
$$

Then $`\mathcal R_P^\bullet Z`$ is concentrated. Every nonzero module
isomorphic to $`\mathcal R_P^{S_P}Z`$ is an irreducible Harish–Chandra module.

**Lean declaration.** [`Upq.Aq.External.trapa`](../../../lean/Upq/Aq/Transitivity.lean#L90). [Printed type](../../../lean/verification/axiom-statements.txt#L28).

**Justification.** [Trapa, Definition 3.4 and Lemma 3.5(c)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=6) supply the hypothesis of [Theorem 3.1(b)(i),(iv)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5) for left induction. Since $`Z^h\simeq Z`$,
[Hermitian duality](Justification.md#normalization-and-the-three-ranges) by [Knapp–Vogan, Proposition 0.43(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=25) and [Theorems 0.44(b) and 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26) gives $`\mathcal R^j_P Z\simeq(\mathcal L_j Z)^h`$
for $`0\le j\le 2S_P`$. Finite length permits dualizing the simplicity
assertion. Above $`2S_P`$ the relative cochains vanish. Lean proves the
equivalence with [admissible ordering](../../../lean/Upq/Aq/Transitivity.lean#L67).

### 7. Concentration, irreducibility and unitarity in the good range

**Assumption.** Let $`P`$ be $`\theta`$-stable and $`Z`$ an irreducible Harish–Chandra
module for its Levi satisfying the [integral central character condition](../../../lean/Upq/Aq/MiddleGood.lean#L25).
In particular the shifted coordinates $`f_i+(1-p-q)/2`$, $`f_i\in\mathbb Z`$,
decrease strictly from any earlier block to any later block. Then
$`\mathcal R_P^\bullet Z`$ is concentrated and $`\mathcal R_P^{S_P}Z`$ is
nonzero, irreducible and Harish–Chandra. It is unitarizable whenever $`Z`$ is.

**Lean declaration.** [`Upq.Aq.External.good_range`](../../../lean/Upq/Aq/RangeTheorems.lean#L21). [Printed type](../../../lean/verification/axiom-statements.txt#L37).

**Justification.** In reverse block order the [determinant](../../../lean/Upq/Aq/RootGrading.lean#L74) adds $`2\rho(\mathfrak u)`$ and the ambient
half-sum contributes $`\rho_{\mathfrak l}-\rho(\mathfrak u)`$. By [Lemma 9](Justification.md#normalization-and-the-three-ranges) the
[shifted coordinates](../../../lean/Upq/Aq/ScalarTwist.lean#L22) therefore test the ordinary Levi character plus $`\rho(\mathfrak u)`$.
This is the good-range condition in [Knapp–Vogan, Definition 0.49, Theorems 0.50(a),(b),(c′) and 0.51(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31). Theorem 0.50(b) transfers
unitarity to right induction, and [Theorem 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26) gives finite length. Lean verifies [the inequalities for the enlargement](../../../lean/Upq/Aq/MiddleGood.lean).

### 8. Spectral sequence for induction in stages

**Assumption.** Let $`P`$ refine one block of $`Q`$ by $`R`$ with
[compatible projections, roots and determinant lines](../../../lean/Upq/Aq/Transitivity.lean#L21).
The exponent on that block of $`Q`$ is zero. Let $`Z,W`$ be the prescribed
determinant lines for $`P,R`$, respectively. For each $`j\geq0`$ there is a
[product](../../../lean/Upq/Aq/Extension.lean#L38) $`V_j`$ of $`\mathcal R_R^j W`$
on this block with the unchanged characters on the other blocks.
There is a first-quadrant cohomological spectral sequence

$$
 E_2^{i,j}\simeq\mathcal R_Q^i V_j
 \quad\Longrightarrow\quad \mathcal R_P^{i+j} Z.
$$

In total degree $`n`$ the terms $`E_{n+2}^{i,n-i}`$ are the successive
quotients of a [finite decreasing filtration](../../../lean/Upq/Aq/SingleRow.lean#L15)
of $`\mathcal R_P^n Z`$.

**Lean declaration.** [`Upq.Aq.External.stageSequence`](../../../lean/Upq/Aq/Transitivity.lean#L105). [Printed type](../../../lean/verification/axiom-statements.txt#L49).

**Justification.** [Vogan, *Representations of Real Reductive Lie Groups*, Proposition 6.3.6, pp. 351–353](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187)
applies because the two normalizing determinants multiply to the fine
determinant. Lean verifies [compatibility](../../../lean/Upq/Aq/Transitivity.lean#L47)
and proves [degeneration in a single row](../../../lean/Upq/Aq/SingleRow.lean#L57).
When the inner induction is concentrated, the [middle-degree isomorphism](../../../lean/Upq/Aq/Transitivity.lean#L118)
follows in every outer range.

## Langlands parameters and block recovery

A [block datum](Justification.md#the-block-labels) specifies row sizes, contents,
shapes, orientations and exponents. A valid multiset of blocks
[labels](../../../lean/Upq/Aq/Parameters.lean#L27) a module if its prescribed compact type
is a lowest type and the module is a subquotient of the prescribed
middle-degree induction from the block principal series.

### 9. Block data for a simple module of real infinitesimal character

**Assumption.** For every irreducible Harish–Chandra module $`X`$ of real infinitesimal
character there exists a [valid ordered datum](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockData.lean#L137)
giving a lowest type of $`X`$, an infinitesimal character of $`X`$ up to permutation
and the [induced series](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L235)
in which $`X`$ occurs as a subquotient. Each exponent $`t`$ in a block of
content $`c`$ contributes $`c+t,c-t`$ to that character. Each unmatched position
contributes $`c`$.

**Lean declaration.** [`Upq.Aq.External.classification`](../../../lean/Upq/Aq/BlockWitness.lean#L76). [Printed type](../../../lean/verification/axiom-statements.txt#L65).

**Justification.** [Wong–Zhang, Definitions 2.1–2.2, Theorem 2.3 and Example 2.4](https://arxiv.org/pdf/2401.15660v3#page=3) give the compact and tempered correspondences. The general
parametrization in [§2.2, Definition 2.5 and the paragraph before Example 2.6](https://arxiv.org/pdf/2401.15660v3#page=6) uses [Method I](Justification.md#the-block-labels), which subtracts $`\rho(\mathfrak u)`$ from
the contents in the Levi. By [Knapp–Vogan, Proposition 0.48](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31) induction restores that shift. The
inducing representation may have dimension greater than one. Lean proves
[validity after forgetting the order](../../../lean/Upq/Aq/BlockWitness.lean#L51) and [comparison with a prescribed integral spectrum](../../../lean/Upq/Aq/BlockWitness.lean#L84).

### 10. Real induction from the block parameters

**Assumption.** Let $`D`$ label an irreducible Harish–Chandra module $`X`$ for
$`U(p,q)`$, where $`p=q+h`$. Suppose $`D`$ has no parallelograms, every
lower position is paired, and the unpaired upper contents form $`\rho_h`$.
Let $`(\gamma_i,\nu_i)`$ enumerate the [pairs](../../../lean/Upq/Aq/Saturation.lean#L25)
$`(2c,t)`$ of doubled content and exponent, with $`\gamma`$ weakly decreasing,
$`\nu_i\ge0`$ and $`\nu\circ\sigma`$ weakly decreasing. Then $`X`$ is a
subquotient of every realization of [the principal series](#3-the-compact-picture-and-elementary-intertwining-operators)
$`I_\sigma(\gamma,\nu)`$, including every order among equal exponents.

**Lean declaration.** [`Upq.Aq.External.methodII`](../../../lean/Upq/Aq/LargeFlag.lean#L21). [Printed type](../../../lean/verification/axiom-statements.txt#L74).

**Justification.** In [Wong–Zhang, §2.1, Method II, steps (i) and (iii)](https://arxiv.org/pdf/2401.15660v3#page=5) each pair gives the character $`(z/|z|)^{2c}|z|^{2t}`$. The
residual highest weight is $`\rho_h-\rho_h=0`$. By [§2.2, Method II and the paragraph before Example 2.6](https://arxiv.org/pdf/2401.15660v3#page=7) the [lowest type identifies the same constituent](Justification.md#the-block-labels) in both
constructions. Lean proves the [constraints on unpaired entries](../../../lean/Upq/Aq/Saturation.lean) and the [passage to a quotient](../../../lean/Upq/Aq/LargeFlag.lean#L48).

### 11. Equality of the designated real Langlands parameters

**Assumption.** Suppose $`D,E`$ label irreducible Harish–Chandra modules $`X,Y`$ for the
same pair. For each datum form [two multisets](../../../lean/Upq/Aq/RestoreLabels.lean#L21).

1. Record $`(2c,t)`$ once for each strictly positive exponent $`t`$ in a block
   of content $`c`$.
2. For each recorded pair delete one position in each row of its block.
   Discard empty blocks. Keep each remaining block with its new row sizes,
   original content, shape and orientation, and all exponents zero.

Then $`X\simeq Y`$ if and only if the first multisets agree and the second
multisets agree.

**Lean declaration.** [`Upq.Aq.External.langlands`](../../../lean/Upq/Aq/RestoreLabels.lean#L67). [Printed type](../../../lean/verification/axiom-statements.txt#L89).

**Justification.** By [Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32) it suffices to compare the Langlands triples. [Wong–Zhang, Theorem 2.3](https://arxiv.org/pdf/2401.15660v3#page=3) and [§§2.1–2.2, Method II](https://arxiv.org/pdf/2401.15660v3#page=6) identify
the residual tempered representation. Applying the orientation rule of [Wong, end of Example 4.9, p. 14, before Definition 4.10](https://arxiv.org/pdf/2210.08684#page=14),
[Lemma 10](Justification.md#orientation-and-the-two-multisets) reconstructs the parameters modulo the permitted changes. A parallelogram
loses its orientation only when it disappears. Lean proves [validity of the residual blocks](../../../lean/Upq/Aq/RestoreLabels.lean#L45) and [cancellation of common factors](../../../lean/Upq/Aq/RestoreLabels.lean#L57).

### 12. Induction from three separated consecutive parts of a block datum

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

**Lean declaration.** [`Upq.Aq.External.separatedPartition`](../../../lean/Upq/Aq/Recovery.lean#L25). [Printed type](../../../lean/verification/axiom-statements.txt#L96).

**Justification.** [Salamanca-Riba–Vogan, (2.3a)–(2.3h)](https://math.mit.edu/~dav/unitAMrev.pdf#page=17) and [Theorem 2.13(a)–(b)](https://math.mit.edu/~dav/unitAMrev.pdf#page=18) identify the distinguished subquotient of left induction
by its lowest types, as computed in [Salamanca-Riba–Vogan, Proposition 2.8 and Theorems 2.9 and 2.13](https://math.mit.edu/~dav/unitAMrev.pdf#page=15). The [root count](dependence.md#the-shift-in-entry-12) distinguishes the outer shift
from the inner shift after [Wong–Zhang, §2.3, (7)](https://arxiv.org/pdf/2401.15660v3#page=8). The gaps give the strict good range, so
[Knapp–Vogan, Theorem 0.50(a),(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31) identifies the middle degrees. Using induction in stages by [Vogan, Proposition 6.3.6](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187),
[Lemma 11](Justification.md#restoring-the-three-parts) recovers the full parameters in right induction. The lowest type alone
would be insufficient. Lean proves [separation and restoration](../../../lean/Upq/Aq/RestoreLabels.lean#L157) and [passes from the subquotient to an isomorphism](../../../lean/Upq/Aq/Recovery.lean#L37).

## Euler classes and compact multiplicities

Write $`[A]`$ for the class of a finite-length module, with composition
multiplicities, and $`K_L=K\cap L`$ for the compact Levi subgroup. Put
$`U_c=\mathfrak u\cap\mathfrak k`$ and $`U_n=\mathfrak u\cap\mathfrak p`$.
The [centered Euler class](../../../lean/Upq/Aq/CenteredClass.lean#L95) is the finite sum
$`\mathcal E_P(Z)=\sum_j(-1)^{j+S_P}[\mathcal R_P^jZ]`$.
For finite-dimensional $`Z`$, its [existence](../../../lean/Upq/Aq/EulerFinite.lean)
and [independence of the realization of the inducing character](../../../lean/Upq/Aq/EulerValues.lean)
follow in Lean from entry 9.

### 13. Blattner multiplicity with a Harish–Chandra coefficient

**Assumption.** Suppose $`\mathcal R_P^\bullet Z`$ is concentrated and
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

**Lean declaration.** [`Upq.Aq.External.blattner`](../../../lean/Upq/Aq/CompactEuler.lean#L447). [Printed type](../../../lean/verification/axiom-statements.txt#L116).

**Justification.** [Vogan, Theorem 6.3.12, pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190)
applies to finite-length inducing modules. [Lemma 12](Justification.md#euler-classes-and-finite-characters)
identifies the compact cochain pairing and the sign in degree $`S_P`$.
Lean proves the [Cauchy decomposition](../../../lean/Upq/Aq/RectangularCauchy.lean#L64),
[finite support](../../../lean/Upq/Aq/CompactEuler.lean#L351) and the [two-rectangle formula](../../../lean/Upq/Aq/CompactEuler.lean#L474).
The distinguished block may be infinite-dimensional.

### 14. Blattner formula for finite-dimensional inducing modules

**Assumption.** Let $`Z`$ be a finite-dimensional Levi module and
$`F`$ a simple compact type. Write $`(r_i,s_i)`$ for the block signatures.
Choose compatible orders on the two compact rows, increasing in block
index, and write $`\Delta_K^+`$ and $`\Delta_{K_L}^+`$ for the resulting
positive compact roots. Write $`\Phi_n`$ for the weights of $`U_n`$.
The [constant term](../../../lean/Upq/Aq/BlattnerCoefficient.lean#L15) satisfies

$$
 \begin{aligned}
 |W_{K_L}|\,[\mathcal E_P(Z):F]_K
  ={}&[e^0]\ \mathrm{ch}(Z)\,\mathrm{ch}(F^*)
     \prod_{\alpha\in\Delta_K^+}(1-e^\alpha)\\
   &\quad{}\cdot\prod_{\alpha\in\Delta_{K_L}^+}(1-e^{-\alpha})
     \prod_{\beta\in\Phi_n}\sum_{k\geq1} e^{k\beta}.
 \end{aligned}
$$

Here $`|W_{K_L}|=\prod_i r_i!s_i!`$. The character of $`Z`$ is taken in any
diagonal eigenbasis. Its coordinates may be assigned to the two rows
in any order preserving the block labels and the prescribed row sizes.

**Lean declaration.** [`Upq.Aq.Pf.External.finiteBlattner`](../../../lean/Upq/Aq/CompactTests.lean#L116). [Printed type](../../../lean/verification/axiom-statements.txt#L135).

**Justification.** Apply [Vogan, Theorem 6.3.12 and (6.3.13), pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190)
and [Weyl integration, Conrad–Landesman, Theorem 15.3](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=66)
as in [the compact formula](Justification.md#the-compact-formula).
Lean proves the [Levi character identity](../../../lean/Upq/Aq/LeviReorder.lean),
the [dual Weyl formula](../../../lean/Upq/Aq/WeylDual.lean) and
[stabilization of the finite sums](../../../lean/Upq/Aq/RootPartition.lean#L45).

## External bibliography

- [On Some Conjectures of the Unitary Dual of U(p,q)](https://arxiv.org/pdf/2210.08684). K. D. Wong, arXiv:2210.08684v3, Algorithm 2.3, Theorem 2.4, Proposition 4.5, Definition 4.7 and the end of Example 4.9.
- [Smooth Fréchet Globalizations of Harish-Chandra Modules](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf#page=45). J. Bernstein and B. Krötz, Theorem 10.6 and §10.4.
- [The Langlands classification](https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=140). Y. Sakellaridis, notes on automorphic representations, Definition 10.5.1 and Theorem 10.5.2.
- [Real Geometric Invariant Theory and Ricci Soliton Metrics on Two-step Nilmanifolds](https://math.ou.edu/~mjablonski/math/Jablonski-Thesis_main-04-10-2008.pdf#page=61). M. Jablonski, dissertation, Lemma 4.18.
- [A Langlands classification for unitary representations](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-exposition-of-salamanca-vogan.pdf#page=8). D. A. Vogan, Jr., Advanced Studies in Pure Mathematics 26, §3, Lemma 3.2.
- [Functions on Symmetric Spaces and Oscillator Representation](https://www.math.lsu.edu/~hongyu/pub/fun_thetaf.pdf). H. He, equation (1) and p. 11.
- [Gaussian Quantum Information](https://arxiv.org/pdf/1110.3234#page=8). C. Weedbrook et al., equations (40)–(41).
- [Representations of Real Reductive Lie Groups](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf). D. A. Vogan, Jr., Progress in Mathematics 15, Birkhäuser, 1981. See §§4.1 and 6.1–6.3.
- [Lie Groups and Lie Algebras](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf). P. Etingof, MIT notes, Spring 2024.
- [Harmonic Analysis in Phase Space](https://press.princeton.edu/books/ebook/9781400882427/harmonic-analysis-in-phase-space-pdf). G. B. Folland, Annals of Mathematics Studies 122, Princeton University Press, 1989.
- [Invariants and K-spectrums of Local Theta Lifts](https://arxiv.org/abs/1302.1031). H. Y. Loke and J.-J. Ma, arXiv:1302.1031.
- [First Occurrence for the Dual Pairs U(p,q), U(r,s)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf). A. Paul, Canadian Journal of Mathematics 51 (1999), 636–657.
- [Theta Correspondence and the Orbit Method](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf). B. Sun and C.-B. Zhu, Proceedings of the International Congress of Mathematicians 2022.
- [Intertwining Operators for Semisimple Groups, II](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf). A. W. Knapp and E. M. Stein, Inventiones Mathematicae 60 (1980), 9–84.
- [The Unitary Dual of U(n,2)](https://doi.org/10.1093/imrn/rnae097). K. D. Wong and H. Zhang, International Mathematics Research Notices 2024, 10678–10707. The references to §2 use the authors’ [version 3](https://arxiv.org/pdf/2401.15660v3).
- [Unitary Representations of Real Reductive Groups](https://math.mit.edu/~dav/hermitianFormsSMF.pdf). J. Adams, M. van Leeuwen, P. Trapa and D. A. Vogan, Jr., Astérisque 417 (2020).
- [Homogeneous Functions on Light Cones: The Infinitesimal Structure of Some Degenerate Principal Series Representations](https://arxiv.org/abs/math/9301214). R. Howe and E.-C. Tan, Bulletin of the American Mathematical Society 28 (1993), 1–74.
- [Intertwinings among Principal Series of SL₂(C)](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf). P. Garrett, notes dated 17 July 2014.
- [Cohomological Induction and Unitary Representations](https://www.math.stonybrook.edu/~aknapp/books/kv.html). A. W. Knapp and D. A. Vogan, Jr., Princeton Mathematical Series 45, 1995.
- [Annihilators and Associated Varieties of A_q(λ) Modules for U(p,q)](https://www.math.utah.edu/~ptrapa/newestaql.pdf). P. E. Trapa, [Compositio Mathematica 129 (2001), 1–45](https://doi.org/10.1023/A:1013115223377).
- [Math 210C. Compact Lie Groups](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf). B. Conrad and A. Landesman, Stanford lecture notes.
- [On the Classification of Unitary Representations of Reductive Lie Groups](https://math.mit.edu/~dav/unitAMrev.pdf). S. A. Salamanca-Riba and D. A. Vogan, Jr., Annals of Mathematics 148 (1998), 1067–1133.
