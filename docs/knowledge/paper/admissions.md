# Assumptions and references

The 12 entries below cover 13 project axioms. The [dependency table](dependence.md#which-assumptions-are-used)
records which assumptions each theorem uses. The [justifications](Justification.md) give the precise hypotheses and explain how the cited results apply.

| Result | Project axioms used |
| --- | ---: |
| [Theorem 1.1](../../../lean/Upq/Main.lean) | 6 |
| [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), each of its eight forms | 12 |
| [Corollary 1.4](../../../lean/Upq.lean) | 13 |

The two theorems share five assumptions. The [counts](../../../lean/verification/dependencies.txt)
exclude the logical axioms `propext`, `Classical.choice` and `Quot.sound`.

## Contents

- [The algebraic pair](#the-algebraic-pair)
- [Ordinary theta correspondence](#ordinary-theta-correspondence)
- [Normalized real parabolic induction](#normalized-real-parabolic-induction)
- [Cohomological induction](#cohomological-induction)
- [Langlands parameters and block recovery](#langlands-parameters-and-block-recovery)
- [Euler classes and compact multiplicities](#euler-classes-and-compact-multiplicities)

## The algebraic pair

### 1. The Harish–Chandra pair of $`U(p,q)`$

**Statement.** For all $`p,q\geq0`$, the group $`U(p,q)`$ admits the algebraic Harish–Chandra pair

$$
(\mathfrak g,K_{\mathbb C})=
\bigl(\mathfrak{gl}_{p+q}(\mathbb C),\mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)\bigr).
$$
The maximal compact subgroup $`K=U(p)\times U(q)`$ acts by block-diagonal conjugation.
Its real points separate regular functions on $`K_{\mathbb C}`$. The irreducible
$`K`$-types are parametrized by pairs of dominant integral weights
$$
(\mu_1\geq\cdots\geq\mu_p\mid\mu_{p+1}\geq\cdots\geq\mu_{p+q}).
$$

**References.**

- T. Kobayashi, [*Singular Unitary Representations and Discrete Series for Indefinite Stiefel Manifolds U(p,q;F)/U(p−m,q;F)*](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/18-Memoirs92.pdf#page=26), Memoirs of the American Mathematical Society **95**, no. 462 (1992), §2.3, p. 22.
- A. W. Knapp, [*Lie Groups Beyond an Introduction*](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=466), 2nd ed., Progress in Mathematics **140**, Birkhäuser (2002), Proposition 7.19(a), p. 448.
- P. Etingof, [*Lie Groups and Lie Algebras*](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf), MIT OpenCourseWare 18.755 (2024), Theorem 25.17 and §27.3.

**Lean.** [External assumption](../../../lean/Upq/StandardPair.lean#L9 "Upq.External.standardPair") · [Printed type](../../../lean/verification/axiom-statements.txt#L1) · [Justification](Justification.md#algebraic-hypotheses)

## Ordinary theta correspondence

### 2. The oscillator representation and the invariant Hermitian form

**Statement.** Let $`X`$ be an irreducible Hermitian Harish–Chandra module for $`U(p,q)`$,
where $`p,q>0`$, with integral infinitesimal character $`\Lambda`$. Suppose its
invariant Hermitian form is positive definite on a specified lowest $`K`$-type
of multiplicity one. Fix $`a,b\in\mathbb Z`$.

For all $`r,s\geq p+q`$ with $`r-s=a-b`$, there exist compatible
[oscillator realizations](Justification.md#oscillator-hypotheses) for
$`U(p,q)\times U(r,s)`$ with the following properties.

1. For the types obtained from joint harmonics, the highest weight spaces of minimum polynomial degree decompose orthogonally according to the compact tensor product multiplicities, with the source form conjugated.
2. Evaluation maps these spaces onto the corresponding highest weight spaces of the Harish–Chandra module $`T`$ of the lift.
3. Every irreducible quotient of $`T`$ contains the types corresponding to the source types of minimum degree relative to $`(a,b)`$. Its infinitesimal character, up to permutation, is

   $$
   \left(\Lambda-\tfrac{a+b}{2},\rho_{r+s-p-q}\right)+\tfrac{q-p}{2},
   $$

   where scalar shifts act on every coordinate and $`\rho_k=((k-1)/2,\ldots,(1-k)/2)`$ with successive difference $`-1`$ and $`\rho_0`$ empty.
4. Passing from $`(r,s)`$ to $`(r+1,s+1)`$ preserves polynomial degree. On the embedded vectors the Cartan integrand acquires the factor $`\prod_{i=1}^{\min(p,q)}\cosh(t_i)^{-2}`$.
5. A single Cartan measure and a bound $`N`$ suffice for all $`r+s\geq N`$. The integral converges absolutely and gives the real part of an invariant Hermitian form which annihilates the infinitesimal relations and descends to $`T`$.

**References.**

- G. B. Folland, [*Harmonic Analysis in Phase Space*](https://press.princeton.edu/books/ebook/9781400882427/harmonic-analysis-in-phase-space-pdf), Annals of Mathematics Studies **122**, Princeton University Press (1989), Chapter 4.
- H. Y. Loke and J.-J. Ma, [*Invariants and K-spectrums of Local Theta Lifts*](https://arxiv.org/pdf/1302.1031#page=7), Compositio Mathematica **151** (2015), 179–206, §1 and Proposition 2.1, (7)–(9).
- A. Paul, [*First Occurrence for the Dual Pairs U(p,q), U(r,s)*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf), Canadian Journal of Mathematics **51** (1999), 636–657, Lemma 2.5 and Theorems 2.2(2) and 2.11.
- J. Bernstein and B. Krötz, [*Smooth Fréchet Globalizations of Harish-Chandra Modules*](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf#page=45), Israel Journal of Mathematics **199** (2014), 45–111, Theorem 10.6 and §10.4.
- B. Sun and C.-B. Zhu, [*Theta Correspondence and the Orbit Method*](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf), Proceedings of the International Congress of Mathematicians 2022, vol. **4**, EMS Press (2023), 3062–3078, Definition 2.2 and (2.1)–(2.3).
- C. Weedbrook, S. Pirandola, R. García-Patrón, N. J. Cerf, T. C. Ralph, J. H. Shapiro and S. Lloyd, [*Gaussian Quantum Information*](https://arxiv.org/pdf/1110.3234#page=8), Reviews of Modern Physics **84** (2012), 621–669, (40)–(41).
- H. He, [*Functions on Symmetric Spaces and Oscillator Representation*](https://www.math.lsu.edu/~hongyu/pub/fun_thetaf.pdf), Journal of Functional Analysis **244** (2007), 536–564, (1) and the Cartan determinant calculation on p. 11 of the linked manuscript.

**Lean.** [External assumption](../../../lean/Upq/OscillatorResults.lean#L191 "Upq.External.ordinaryFock") · [Printed type](../../../lean/verification/axiom-statements.txt#L2) · [Justification](Justification.md#oscillator-hypotheses)

## Normalized real parabolic induction

Let $`p\geq n\geq0`$ be integers. In $`\mathbb C^{p+n}`$ with the standard Hermitian form of signature $`(p,n)`$, pair each negative
coordinate vector $`b_i`$ with a distinct positive coordinate vector $`a_i`$.
Put $`x_i=(a_i+b_i)/\sqrt2`$ and $`y_i=(a_i-b_i)/\sqrt2`$.
A permutation $`\sigma`$ of $`0,\ldots,n-1`$ determines the following nested isotropic subspaces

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

Write $`I(\gamma,\nu)=I_\sigma(\gamma,\nu)`$ for this normalized principal series, with the coordinates ordered by $`\sigma`$. The closed positive Weyl chamber is given by $`\nu_{\sigma(0)}\geq\cdots\geq\nu_{\sigma(n-1)}\geq0`$ for $`n>0`$, with no restriction for $`n=0`$. A [lowest $`K`$-type](../../../lean/Upq/Statement.lean#L106) minimizes $`\|\mu+2\rho_K\|^2`$ among the occurring highest weights $`\mu`$, where $`\rho_K=(\rho_p,\rho_n)`$.

### 3. The compact picture and elementary intertwining operators

**Statement.** For each $`\gamma`$, the normalized principal series $`I_\sigma(\gamma,\nu)`$
for all orders $`\sigma`$ and all real exponents $`\nu`$ admit a common compact
realization as Harish–Chandra modules. Evaluation at the identity satisfies compact Frobenius reciprocity
and satisfies the differentiated transformation law for $`\chi_{\gamma,\nu}\delta_{P_\sigma}^{1/2}`$,
where $`\delta_{P_\sigma}`$ is the parabolic modulus. The compact integral pairs
the representations with exponents $`\nu`$ and $`-\nu`$.

There are intertwining operators for changing the sign of a nonnegative last
exponent and interchanging adjacent exponents in weakly decreasing order.
Their restrictions to the compact types satisfy the
[rank-one formulas](Justification.md#principal-series-hypotheses), including the limiting formulas at singular parameters.

**References.**

- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf), Progress in Mathematics **15**, Birkhäuser (1981), Propositions 4.1.12 and 4.1.18, (4.1.13)–(4.1.15).
- A. W. Knapp and E. M. Stein, [*Intertwining Operators for Semisimple Groups, II*](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf), Inventiones Mathematicae **60** (1980), 9–84, Theorems 4.2(iii) and 6.6, (6.3), (6.6) and Proposition 7.1(i), (iii)–(iv).
- R. Howe and E.-C. Tan, [*Homogeneous Functions on Light Cones: The Infinitesimal Structure of Some Degenerate Principal Series Representations*](https://arxiv.org/pdf/math/9301214#page=37), Bulletin of the American Mathematical Society **28** (1993), 1–74, §4, Lemma 4.1.
- P. Garrett, [*Intertwinings among Principal Series of SL₂(C)*](https://www-users.cse.umn.edu/~garrett/m/v/intertwinings_SL2C.pdf), University of Minnesota notes (2014), §2.

**Lean.** [External assumption](../../../lean/Upq/FlagIntertwiners.lean#L156 "Upq.External.compactModel") · [Printed type](../../../lean/verification/axiom-statements.txt#L14) · [Justification](Justification.md#principal-series-hypotheses)

### 4. Lowest compact types of standard modules

**Statement.** Suppose that the inducing parameters are in the closed positive Weyl chamber. Every irreducible quotient of $`I(\gamma,\nu)`$ contains a lowest $`K`$-type of $`I(\gamma,\nu)`$.

**References.**

- J. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary Representations of Real Reductive Groups*](https://math.mit.edu/~dav/hermitianFormsSMF.pdf), Astérisque **417** (2020), Theorem 6.1, Definition 6.3, Proposition 6.6(2) and Theorem 9.2.
- A. W. Knapp, [*Representation Theory of Semisimple Groups: An Overview Based on Examples*](https://press.princeton.edu/books/paperback/9780691090894/representation-theory-of-semisimple-groups), Princeton Mathematical Series **36**, Princeton University Press (1986), Theorem 15.9.
- A. Afgoustidis, [*On the Analogy between Real Reductive Groups and Cartan Motion Groups: The Mackey–Higson Bijection*](https://arxiv.org/pdf/1510.02650#page=10), Cambridge Journal of Mathematics **9** (2021), 551–575, proof of Lemma 4.2.
- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf), Progress in Mathematics **15**, Birkhäuser (1981), Proposition 4.1.18.

**Lean.** [External assumption](../../../lean/Upq/ParabolicParameters.lean#L14 "Upq.External.standardGeneration") · [Printed type](../../../lean/verification/axiom-statements.txt#L16) · [Justification](Justification.md#quotients-on-chamber-walls)

## Cohomological induction

For a block parabolic $`P`$ with nilradical $`\mathfrak u`$, put
$`S_P=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$. Write $`\mathcal R_P^j`$
for [normalized right cohomological induction](Justification.md#normalization-and-the-three-ranges)
with the twist $`\det\mathfrak u`$. Write $`\rho(\mathfrak u)`$ for half the sum of the roots in $`\mathfrak u`$. Concentration means vanishing in every degree
$`j\ne S_P`$.

### 5. Unitarity in the weakly fair range

**Statement.** Let $`P`$ be $`\theta`$-stable and let $`\mathbb C_\lambda`$ be a unitary
determinant character of its Levi subgroup. Suppose that
$$
\langle\lambda+\rho(\mathfrak u),\alpha^\vee\rangle\geq0
\qquad(\alpha\in\Delta(\mathfrak u)).
$$
Then $`\mathcal R_P^{S_P}(\mathbb C_\lambda)`$ is either zero or unitarizable.

**References.**

- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf), Princeton Mathematical Series **45**, Princeton University Press (1995), Definition 0.52 and Theorems 0.53(b) and 0.54.

**Lean.** [External assumption](../../../lean/Upq/Aq/WeaklyFair.lean#L126 "Upq.Aq.External.weaklyFair") · [Printed type](../../../lean/verification/axiom-statements.txt#L22) · [Justification](Justification.md#normalization-and-the-three-ranges)

### 6. Irreducibility in the mediocre range

**Statement.** Let $`P`$ be a block parabolic with Levi subgroup
$`\prod_i U(p_i,q_i)`$. Put $`n_i=p_i+q_i`$ and
$`Z=\boxtimes_i\det^{\lambda_i}`$ with $`\lambda_i\in\mathbb Z`$.
Suppose that for every $`i<j`$,
$$
\lambda_i-\lambda_j\geq-\max(n_i,n_j)-\sum_{i<k<j}n_k.
$$
Then $`\mathcal R_P^j(Z)=0`$ for $`j\ne S_P`$, and $`\mathcal R_P^{S_P}(Z)`$
is either zero or an irreducible Harish–Chandra module.

**References.**

- P. E. Trapa, [*Annihilators and Associated Varieties of A_q(λ) Modules for U(p,q)*](https://www.math.utah.edu/~ptrapa/newestaql.pdf), Compositio Mathematica **129** (2001), 1–45, Theorem 3.1(b)(i), (iv), Definition 3.4 and Lemma 3.5(c).
- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf), Princeton Mathematical Series **45**, Princeton University Press (1995), Proposition 0.43(b) and Theorems 0.44(b) and 0.46(b).

**Lean.** [External assumption](../../../lean/Upq/Aq/Transitivity.lean#L40 "Upq.Aq.External.trapa") · [Printed type](../../../lean/verification/axiom-statements.txt#L28) · [Justification](Justification.md#normalization-and-the-three-ranges)

### 7. The good-range theorem

**Statement.** Let $`P`$ be $`\theta`$-stable and let $`Z`$ be an irreducible Harish–Chandra
module for its Levi subgroup. Suppose that $`\Lambda_Z+\rho(\mathfrak u)`$
has coordinates in $`\mathbb Z+(1-p-q)/2`$, where $`\Lambda_Z`$ represents
the infinitesimal character of $`Z`$, and that
$$
\langle\Lambda_Z+\rho(\mathfrak u),\alpha^\vee\rangle>0
\qquad(\alpha\in\Delta(\mathfrak u)).
$$
Then $`\mathcal R_P^j(Z)=0`$ for $`j\ne S_P`$ and $`\mathcal R_P^{S_P}(Z)`$
is a nonzero irreducible Harish–Chandra module. If $`Z`$ is unitarizable,
so is $`\mathcal R_P^{S_P}(Z)`$.

**References.**

- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf), Princeton Mathematical Series **45**, Princeton University Press (1995), Definition 0.49 and Theorems 0.46(b), 0.50(a), (b), (c′) and 0.51(b).

**Lean.** [External assumption](../../../lean/Upq/Aq/RangeTheorems.lean#L21 "Upq.Aq.External.good_range") · [Printed type](../../../lean/verification/axiom-statements.txt#L37) · [Justification](Justification.md#normalization-and-the-three-ranges)

## Langlands parameters and block recovery

A [block datum](Justification.md#the-block-labels) specifies row sizes, contents,
shapes, orientations and exponents. A valid multiset of blocks
[labels](../../../lean/Upq/Aq/Parameters.lean#L27) a module if its prescribed compact type
is a lowest type and the module is a subquotient of the prescribed
middle-degree induction from the block principal series.

### 8. Classification of irreducible Harish-Chandra modules with real infinitesimal character

#### (a) Existence

**Statement.** Every irreducible Harish–Chandra module $`X`$ for $`U(p,q)`$ with real
infinitesimal character admits a combinatorial $`\theta`$-stable datum $`D`$.
The prescribed $`K`$-type of $`D`$ is a lowest $`K`$-type of $`X`$, and $`X`$ occurs
as a subquotient of the cohomological induction associated with $`D`$.

The infinitesimal character of $`X`$ is obtained, up to permutation, by assigning
$`c+t,c-t`$ to each pair of content $`c`$ and exponent $`t`$, and $`c`$ to each
unpaired position of content $`c`$.

**References.**

- K. D. Wong and H. Zhang, [*The Unitary Dual of U(n,2)*](https://arxiv.org/pdf/2401.15660v3), International Mathematics Research Notices **2024**, no. 14 (2024), 10678–10707, Definitions 2.1–2.2 and 2.5, Theorem 2.3, Example 2.4 and §2.2, Method I.
- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf), Princeton Mathematical Series **45**, Princeton University Press (1995), Proposition 0.48.

**Lean.** [External assumption](../../../lean/Upq/Aq/BlockWitness.lean#L76 "Upq.Aq.External.classification") · [Printed type](../../../lean/verification/axiom-statements.txt#L49) · [Justification](Justification.md#the-block-labels)

#### (b) Uniqueness

**Statement.** Let $`D,E`$ label irreducible Harish–Chandra modules $`X,Y`$ for the same group.
Then $`X\simeq Y`$ if and only if the following two conditions hold.

1. The multisets of pairs $`(2c,t)`$ of doubled content and strictly positive exponent coincide.
2. After deleting one position in each row for every such pair, the remaining multisets of blocks coincide, including their row sizes, contents, shapes and orientations. Empty blocks are discarded and zero exponents are retained.

**References.**

- J. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary Representations of Real Reductive Groups*](https://math.mit.edu/~dav/hermitianFormsSMF.pdf), Astérisque **417** (2020), Theorem 6.1.
- K. D. Wong and H. Zhang, [*The Unitary Dual of U(n,2)*](https://arxiv.org/pdf/2401.15660v3), International Mathematics Research Notices **2024**, no. 14 (2024), 10678–10707, Theorem 2.3 and §§2.1–2.2, Method II.
- K. D. Wong, [*On Some Conjectures of the Unitary Dual of U(p,q)*](https://arxiv.org/pdf/2210.08684v3#page=14), arXiv:2210.08684v3 (2024), Example 4.9, p. 14 of the linked version.

**Lean.** [External assumption](../../../lean/Upq/Aq/RestoreLabels.lean#L67 "Upq.Aq.External.langlands") · [Printed type](../../../lean/verification/axiom-statements.txt#L73) · [Justification](Justification.md#orientation-and-the-two-multisets)

### 9. Real induction from the block parameters

**Statement.** Let $`D`$ label an irreducible Harish–Chandra module $`X`$ for
$`U(p,q)`$, where $`p=q+h`$. Suppose $`D`$ has no parallelograms, every
lower position is paired, and the unpaired upper contents form $`\rho_h`$.
Let $`(\gamma_i,\nu_i)`$ enumerate the pairs
$`(2c,t)`$ of doubled content and exponent, with $`\gamma`$ weakly decreasing,
$`\nu_i\ge0`$ and $`\nu\circ\sigma`$ weakly decreasing. Then $`X`$ is a
subquotient of every realization of [the principal series](#3-the-compact-picture-and-elementary-intertwining-operators)
$`I_\sigma(\gamma,\nu)`$, including every order among equal exponents.

**References.**

- K. D. Wong and H. Zhang, [*The Unitary Dual of U(n,2)*](https://arxiv.org/pdf/2401.15660v3), International Mathematics Research Notices **2024**, no. 14 (2024), 10678–10707, §2.1, Method II, steps (i) and (iii), and §2.2 immediately before Example 2.6.

**Lean.** [External assumption](../../../lean/Upq/Aq/LargeFlag.lean#L21 "Upq.Aq.External.methodII") · [Printed type](../../../lean/verification/axiom-statements.txt#L58) · [Justification](Justification.md#the-block-labels)

### 10. Cohomological induction from three consecutive groups of blocks

**Statement.** Let $`N=p+q>0`$ and $`m,M`$ be positive integers. Let $`D`$ label an
irreducible Harish–Chandra module $`X`$ for $`U(p,q)`$. Suppose its signed
coordinates form $`L+(1-N)/2`$ for a multiset of integers
$`L`$ satisfying $`-M<x<M+N-1`$ for every $`x\in L`$. Take labels for
$`\det^M`$ and $`\det^{-M}`$ on the two outer $`U(m)`$ factors.
Add $`N+m`$ and $`-(N+m)`$, respectively, to their doubled contents.
Assume the three resulting parts, with $`D`$ in the middle, form a valid
datum with strictly decreasing contents between parts. If the normalized right induction of
$`\det^M\boxtimes X\boxtimes\det^{-M}`$ to $`U(p,q+2m)`$ in middle degree
is irreducible, it has a simple Harish–Chandra subquotient with this full
datum, including the exponents and residual orientations.

**References.**

- S. A. Salamanca-Riba and D. A. Vogan, Jr., [*On the Classification of Unitary Representations of Reductive Lie Groups*](https://math.mit.edu/~dav/unitAMrev.pdf), Annals of Mathematics **148** (1998), 1067–1133, (2.3a)–(2.3h), Proposition 2.8 and Theorems 2.9 and 2.13(a)–(b).
- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf), Princeton Mathematical Series **45**, Princeton University Press (1995), Theorem 0.46(b), Proposition 0.48 and Theorem 0.50(a)–(b).
- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf), Progress in Mathematics **15**, Birkhäuser (1981), Proposition 6.3.6.
- K. D. Wong and H. Zhang, [*The Unitary Dual of U(n,2)*](https://arxiv.org/pdf/2401.15660v3), International Mathematics Research Notices **2024**, no. 14 (2024), 10678–10707, §2.3, (6)–(8), for the block notation.

**Lean.** [External assumption](../../../lean/Upq/Aq/Recovery.lean#L25 "Upq.Aq.External.separatedPartition") · [Printed type](../../../lean/verification/axiom-statements.txt#L80) · [Justification](Justification.md#restoring-the-three-parts)

## Euler classes and compact multiplicities

Write $`[A]`$ for the class of a finite-length module, with composition
multiplicities, and $`K_L=K\cap L`$ for the compact Levi subgroup. Put
$`U_c=\mathfrak u\cap\mathfrak k`$ and $`U_n=\mathfrak u\cap\mathfrak p`$.
The [centered Euler class](../../../lean/Upq/Aq/CenteredClass.lean#L95) is the finite sum
$`\mathcal E_P(Z)=\sum_j(-1)^{j+S_P}[\mathcal R_P^jZ]`$.
For finite-dimensional $`Z`$, its [existence](../../../lean/Upq/Aq/EulerFinite.lean)
and [independence of the realization of the inducing character](../../../lean/Upq/Aq/EulerValues.lean)
follow in Lean from entry 8.

### 11. The generalized Blattner formula

**Statement.** Suppose that $`\mathcal R_P^j(Z)=0`$ for $`j\ne S_P`$ and that
$`Y=\mathcal R_P^{S_P}(Z)`$ is Harish–Chandra. Suppose that $`Z`$ is a determinant
character on all but at most one Levi factor, on which a Harish–Chandra
module is allowed. Write $`U_n`$ as a nonempty sum of the rectangular
spaces $`A\otimes B^*`$ between opposite compact rows in distinct blocks,
with $`A`$ earlier than $`B`$. Each nonzero rectangle occurs once, and each
row outside the exceptional factor meets at most one rectangle.

For every irreducible $`K`$-type $`F`$,
$$
\begin{aligned}
[Y:F]_K
&=\Big\langle F|_{K_L}\otimes\bigwedge\nolimits_{-1}U_c^*,\\
&\qquad Z|_{K_L}\otimes\det U_n\otimes\mathrm{Sym}(U_n)\Big\rangle_{K_L}.
\end{aligned}
$$
Here $`\bigwedge_{-1}V=\sum_j(-1)^j\bigwedge^j V`$ and the pairing is the
inner product of compact characters, extended by additivity.

**References.**

- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf), Progress in Mathematics **15**, Birkhäuser (1981), Theorem 6.3.12, pp. 357–358.

**Lean.** [External assumption](../../../lean/Upq/Aq/CompactEuler.lean#L447 "Upq.Aq.External.blattner") · [Printed type](../../../lean/verification/axiom-statements.txt#L100) · [Justification](Justification.md#compact-multiplicity-pairing)

### 12. Blattner formula for finite-dimensional inducing modules

**Statement.** Let $`Z`$ be a finite-dimensional Levi module and
$`F`$ a simple compact type. Write $`(r_i,s_i)`$ for the block signatures.
Choose compatible orders on the two compact rows, increasing in block
index, and write $`\Delta_K^+`$ and $`\Delta_{K_L}^+`$ for the resulting
positive compact roots. Write $`\Phi_n`$ for the weights of $`U_n`$.
Writing $`[e^0]`$ for the constant term, we have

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

**References.**

- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf), Progress in Mathematics **15**, Birkhäuser (1981), Theorem 6.3.12 and (6.3.13), pp. 357–358.
- B. Conrad and A. Landesman, [*Math 210C. Compact Lie Groups*](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf), Stanford University lecture notes (2018), Theorem 15.3.

**Lean.** [External assumption](../../../lean/Upq/Aq/CompactTests.lean#L116 "Upq.Aq.Pf.External.finiteBlattner") · [Printed type](../../../lean/verification/axiom-statements.txt#L119) · [Justification](Justification.md#the-compact-formula)
