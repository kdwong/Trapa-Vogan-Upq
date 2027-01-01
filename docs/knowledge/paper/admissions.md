# Assumptions and references

The eleven entries below group the seventeen external assumptions used in the proofs.
The [dependency table](dependence.md#which-assumptions-are-used) gives the assumptions for each result.
The [justifications](Justification.md) distinguish the published theorems from the additional hypotheses of each application.

| Result | External assumptions |
| --- | ---: |
| [Theorem 1.1](../../../lean/Upq/Main.lean) | 9 |
| [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), in each of its eight forms | 16 |
| [Corollary 1.4](../../../lean/Upq.lean) | 17 |

The two theorems share eight assumptions. The [counts](../../../lean/verification/dependencies.txt) exclude the three logical axioms of Lean.

## I. The group and its maximal compact subgroup

Throughout, let $`G=U(p,q)`$, $`K=U(p)\times U(q)`$ and $`N=p+q`$, with $`p,q\geq0`$.
Write $`\mathfrak g=\mathfrak k\oplus\mathfrak p`$ for the complexified Cartan decomposition.
Put $`\rho_n=((n-1)/2,(n-3)/2,\ldots,(1-n)/2)`$, with $`\rho_0`$ empty.

### 1. The Harish–Chandra pair of $`U(p,q)`$

**Statement.** For all $`p,q\geq0`$, the group $`U(p,q)`$ admits the algebraic Harish–Chandra pair

```math
\left(\mathfrak{gl}_{p+q}(\mathbb C),
      \mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)\right).
```

The compact Lie algebra embeds block diagonally, and the complexified compact group $`K_{\mathbb C}`$ acts by conjugation.
For $`J=\mathrm{diag}(I_p,-I_q)`$ the real structures are $`X\mapsto-JX^*J`$ and $`k\mapsto(k^*)^{-1}`$.
The subgroup $`K`$ is Zariski dense in $`K_{\mathbb C}`$. Its irreducible types are parametrized by pairs of dominant integral weights.

**References.**

- T. Kobayashi, [*Singular Unitary Representations and Discrete Series for Indefinite Stiefel Manifolds U(p,q;F)/U(p−m,q;F)*](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/18-Memoirs92.pdf#page=26), Memoirs of the American Mathematical Society **95**, no. 462 (1992), §2.3, p. 22.
- A. W. Knapp, [*Lie Groups Beyond an Introduction*](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=466), 2nd ed., Progress in Mathematics **140**, Birkhäuser (2002), Proposition 7.19(a), p. 448.
- P. Etingof, [*Lie Groups and Lie Algebras*](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf), MIT OpenCourseWare 18.755 (2024), Theorem 25.17 and §27.3.

**Lean.** [External assumption](../../../lean/Upq/StandardPair.lean#L9 "Upq.External.standardPair") · [Printed type](../../../lean/verification/axiom-statements.txt#L1) · [Justification](Justification.md#algebraic-hypotheses)

## II. Principal series

All parabolic inductions are normalized.

For $`p\geq q`$ put $`h=p-q`$. Let $`MAN_0`$ be a minimal parabolic subgroup
with Levi subgroup $`(\mathbb C^\times)^q\times U(h)`$.
For $`\gamma\in\mathbb Z^q`$, $`\nu\in\mathbb R^q`$ and the irreducible $`U(h)`$-module
$`V_\kappa`$ of highest weight $`\kappa`$, write

```math
I(\gamma,\nu;\kappa)=
\mathrm{Ind}_{MAN_0}^{G}
\left(\prod_{i=1}^{q}
\left(\frac{z_i}{|z_i|}\right)^{\gamma_i}|z_i|^{2\nu_i}
\boxtimes V_\kappa\right),\qquad
I(\gamma,\nu)=I(\gamma,\nu;0).
```

Here $`z_i`$ acts on the $`i`$th successive isotropic line. The closed positive Weyl chamber
is given by $`\nu_1\geq\cdots\geq\nu_q\geq0`$. A [lowest $`K`$-type](../../../lean/Upq/Statement.lean#L106)
minimizes $`\|\mu+2\rho_K\|^2`$ among the occurring highest weights $`\mu`$, where $`\rho_K=(\rho_p,\rho_q)`$.

### 2. Lowest $`K`$-types of principal series

**Statement.** Suppose that the inducing parameters are in the closed positive Weyl chamber. Every irreducible quotient of $`I(\gamma,\nu)`$ contains a lowest $`K`$-type of $`I(\gamma,\nu)`$.

The proof uses the following two assumptions.

(a) For $`0\leq r\leq\min(p,q)`$ put $`G_r=U(p-r,q-r)`$. There is a family of normalized inductions
from $`(\mathbb C^\times)^r\times G_r`$ with angular weights $`\gamma_i`$, radial powers $`2\nu_i`$
and a residual module in a class of nonzero limits of discrete series of $`G_r`$, allowing discrete series.
Choose the parabolic so that the exponent is weakly dominant.

- These inductions are additive in the inducing module and have finite length. Their restrictions to $`K`$ are independent of $`\nu`$.
  For $`r=q\leq p`$ and trivial residual type they realize $`I(\gamma,\nu)`$ in every [order of type L](Justification.md#principal-series-hypotheses).
- If $`\nu_i\ne0`$ whenever $`\gamma_i-(p+q-2r)`$ is odd, the irreducible quotient is unique up to isomorphism and contains every lowest $`K`$-type of the induced module.
- If $`\nu_i=0`$, the $`i`$th character may be induced first with the residual module to $`G_{r-1}`$.
  When $`\gamma_i-(p+q-2r)`$ is odd, this inner induction is a direct sum of one or two nonzero limits of discrete series.

(b) Let $`X`$ be an irreducible constituent of $`I(\gamma,0)`$. Every lowest $`K`$-type of $`X`$ is a lowest $`K`$-type of $`I(\gamma,0)`$.

**References.**

- J. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary Representations of Real Reductive Groups*](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32), Astérisque **417** (2020), Theorem 6.1, Definitions 6.3 and 6.5, (6.4), Proposition 6.6(1)–(4), (9.1d), Theorem 9.2, (9.3e) and the [identity after Theorem 21.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=149), pp. 32–36, 51–52, 149.
- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=78), Progress in Mathematics **15**, Birkhäuser (1981), Definition 4.1.3, Lemma 4.1.5, Proposition 4.1.12 and (4.1.13)–(4.1.15), pp. 138–145, and Definition 5.4.18, p. 296.
- A. W. Knapp, [*Representation Theory of Semisimple Groups: An Overview Based on Examples*](https://press.princeton.edu/books/paperback/9780691090894/representation-theory-of-semisimple-groups), Princeton Mathematical Series **36**, Princeton University Press (1986), Theorem 15.9, as cited in the proof of Afgoustidis’s Lemma 4.2.
- A. Afgoustidis, [*On the Analogy between Real Reductive Groups and Cartan Motion Groups: The Mackey–Higson Bijection*](https://arxiv.org/pdf/1510.02650#page=10), Cambridge Journal of Mathematics **9** (2021), 551–575, proof of Lemma 4.2, p. 566 (p. 10 of the linked version).

**Lean.** [Assumption (a) – Induction](../../../lean/Upq/WeakStandards.lean#L55 "Upq.External.weakStandards") · [Printed type](../../../lean/verification/axiom-statements.txt#L2) · [Assumption (b) – Unitary constituents](../../../lean/Upq/WallTypes.lean#L16 "Upq.External.unitaryLowest") · [Printed type](../../../lean/verification/axiom-statements.txt#L3) · [Proof of the quotient theorem](../../../lean/Upq/ParabolicParameters.lean#L10 "Upq.UnitaryPair.Flag.quotient_lowest") · [Justification](Justification.md#principal-series-hypotheses)

### 3. Weyl group invariance of induced characters

**Statement.** (a) On the quasisplit Levi subgroup of a [standard parameter](Justification.md#existence-of-the-parameters), the principal series obtained by reversing the continuous inducing parameters and keeping the compact character fixed have the same irreducible composition factors, with the same multiplicities.

(b) Let $`p\geq q`$, $`\gamma\in\mathbb Z^q`$ and $`\nu\in\mathbb R^q`$. For every irreducible residual representation $`V_\kappa`$ the same conclusion holds for $`I(\gamma,\nu;\kappa)`$ and $`I(\gamma,-\nu;\kappa)`$.

**References.**

- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=78), Progress in Mathematics **15**, Birkhäuser (1981), Theorem 4.1.4, p. 139.

**Lean.** [Assumption (a) – Quasisplit Levi](../../../lean/Upq/Aq/ChangeChamber.lean#L24 "Upq.Aq.External.principalComparison") · [Printed type](../../../lean/verification/axiom-statements.txt#L7) · [Assumption (b) – Minimal parabolic](../../../lean/Upq/Aq/StandardRealization.lean#L26 "Upq.Aq.External.realComparison") · [Printed type](../../../lean/verification/axiom-statements.txt#L15) · [Justification](Justification.md#weyl-group-invariance)

## III. Classification of irreducible Harish–Chandra modules

Let $`\mathfrak q=\mathfrak l+\mathfrak u`$ be a $`\theta`$-stable block parabolic with Levi subgroup $`L`$.
Put $`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$ and let $`\rho(\mathfrak u)`$ be half the sum of the roots in $`\mathfrak u`$.
Write $`\mathcal R_{\mathfrak q}^j`$ for [normalized right cohomological induction](Justification.md#normalization-of-cohomological-induction)
with the twist $`\det\mathfrak u`$.

For a [standard parameter](Justification.md#existence-of-the-parameters) $`D`$ with quasisplit Levi subgroup $`L`$,
let $`I_L^-(D)`$ denote its principal series in the closed negative chamber. Write
$`A^-(D)=\mathcal R_{\mathfrak q}^S I_L^-(D)`$ for the full standard module.
The [block description](Justification.md#the-block-labels) records the compact parameter $`c`$
of each factor and one exponent $`t\geq0`$ for each pair of isotropic lines.
The corresponding infinitesimal character has entries $`c+t,c-t`$ on a pair and $`c`$ on an unpaired axis.

### 4. Langlands classification

**Statement.** (a) Every irreducible Harish–Chandra module $`X`$ of $`U(p,q)`$ with real infinitesimal character
embeds into a standard module $`A^-(D)`$. One may choose a [fine compact type](Justification.md#existence-of-the-parameters)
of the Levi subgroup whose highest weight, translated by $`2\rho(\mathfrak u\cap\mathfrak p)`$,
is dominant and occurs in $`X`$.

(b) Let $`D,E`$ be block parameters [designating](Justification.md#the-block-labels)
irreducible Harish–Chandra modules $`X,Y`$ of the same group. Then $`X\simeq Y`$ if and only if both conditions hold.

1. The inducing characters $`z\mapsto(z/|z|)^{2c}|z|^{2t}`$ with $`t>0`$ agree up to permutation.
2. After the corresponding pairs are deleted, the residual parameters have the same signature and determine the same lowest compact type. Pairs with $`t=0`$ are retained.

**References.**

- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=214), Progress in Mathematics **15**, Birkhäuser (1981), Definitions 4.3.5, 4.3.8–9, Theorem 4.3.16, Corollaries 5.4.9 and 5.4.13, Definitions 6.5.1–2, Lemma 6.5.4 and Theorem 6.5.12(a)–(b).
- J. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary Representations of Real Reductive Groups*](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32), Astérisque **417** (2020), Theorem 6.1 and Proposition 6.6(3)–(5).
- D. A. Vogan, Jr., [*Branching to a Maximal Compact Subgroup*](https://math.mit.edu/~dav/khatHOWE2.pdf#page=3), in *Harmonic Analysis, Group Representations, Automorphic Forms and Invariant Theory*, Lecture Notes Series, Institute for Mathematical Sciences, National University of Singapore **12**, World Scientific (2007), 321–401, Theorem 1.2.
- K. D. Wong and H. Zhang, [*The Unitary Dual of U(n,2)*](https://arxiv.org/pdf/2401.15660v3), International Mathematics Research Notices **2024**, no. 14 (2024), 10678–10707, Definitions 2.1–2.2 and 2.5, Example 2.4 and §2.2, Method I and the paragraph preceding Example 2.6.
- K. D. Wong, [*On Some Conjectures of the Unitary Dual of U(p,q)*](https://arxiv.org/pdf/2210.08684v3#page=14), Advances in Mathematics **442** (2024), 109584, end of Example 4.9, p. 14 of the linked version.

**Lean.** [Assumption (a) – Existence](../../../lean/Upq/Aq/ThetaClassification.lean#L20 "Upq.Aq.External.thetaClassification") · [Printed type](../../../lean/verification/axiom-statements.txt#L23) · [Assumption (b) – Uniqueness](../../../lean/Upq/Aq/RestoreLabels.lean#L23 "Upq.Aq.External.parameterUniqueness") · [Printed type](../../../lean/verification/axiom-statements.txt#L34) · [Existence in block coordinates](../../../lean/Upq/Aq/ThetaClassification.lean#L58 "Upq.Aq.External.classification") · [Uniqueness in block coordinates](../../../lean/Upq/Aq/RestoreLabels.lean#L30 "Upq.Aq.External.langlands") · [Justification](Justification.md#existence-of-the-parameters)

### 5. Equivalence of standard representations

**Statement.** Suppose that $`p\geq q`$ and that $`D`$ is a standard parameter with maximally split Cartan subgroup.
Identify the paired axes with the $`q`$ pairs of isotropic lines and the remaining axes with the compact factor $`U(h)`$,
where $`h=p-q`$. Suppose that the negative standard parameter has differential

```math
\left(\left(\frac{\gamma_i}{2}+\nu_i,\frac{\gamma_i}{2}-\nu_i\right)_{i=1}^q,
            \kappa+\rho_h\right)
```

in these coordinates, and that the parabolic order and the two half-sum shifts agree on the
[common refinement](Justification.md#real-induction-from-the-block-parameters).
Then there is an isomorphism of Harish–Chandra modules

```math
A^-(D)\simeq I(\gamma,\nu;\kappa).
```

In the submodule order a pair of content $`c`$ and exponent $`t`$ gives $`\gamma_i=2c`$ and $`\nu_i=-t`$.
The unpaired contents, in decreasing order, give $`\kappa+\rho_h`$.

**References.**

- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=217), Progress in Mathematics **15**, Birkhäuser (1981), Corollary 6.3.10 and Proposition 6.6.2(a)–(c), pp. 355, 410–412.
- J. Adams, M. van Leeuwen, P. E. Trapa and D. A. Vogan, Jr., [*Unitary Representations of Real Reductive Groups*](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51), Astérisque **417** (2020), (9.1d), Theorem 9.2, (9.3a)–(9.3i) and Theorem 9.4, pp. 51–54.
- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://doi.org/10.1515/9781400883936), Princeton Mathematical Series **45**, Princeton University Press (1995), Chapter XI, Theorem 11.129, pp. 708–710.
- K. D. Wong and H. Zhang, [*The Unitary Dual of U(n,2)*](https://arxiv.org/pdf/2401.15660v3), International Mathematics Research Notices **2024**, no. 14 (2024), 10678–10707, §2.2, Method II, for the characters of the complex factors.

**Lean.** [External assumption](../../../lean/Upq/Aq/StandardRealization.lean#L19 "Upq.Aq.External.transferOfStandards") · [Printed type](../../../lean/verification/axiom-statements.txt#L42) · [Inducing characters and compact factor](../../../lean/Upq/Aq/MethodII.lean#L21 "Upq.Aq.External.realInduction") · [Trivial residual type](../../../lean/Upq/Aq/MethodII.lean#L49 "Upq.Aq.External.methodII") · [Justification](Justification.md#real-induction-from-the-block-parameters)

## IV. Cohomological induction

### 6. Finite length and induction in stages

**Statement.** (a) For every irreducible Harish–Chandra module $`Z`$ of $`L`$ and every $`j\geq0`$,
the module $`\mathcal R_{\mathfrak q}^j(Z)`$ has a finite composition series with irreducible Harish–Chandra factors.

(b) Let $`\mathfrak q\subseteq\mathfrak q'`$ be $`\theta`$-stable parabolics with Levi subgroups
$`L\subseteq L'=\prod_i L'_i`$, obtained by grouping consecutive factors of $`L`$.
Let $`D`$ be a standard parameter for $`\mathfrak q`$.
Suppose that the inner standard parameters $`D_i`$ retain the ordered signatures, determinant weights
and split differentials of the corresponding factors. Thus the compact parameters in each group
are shifted by $`-\rho(\mathfrak u')`$, where $`\mathfrak u'`$ is the nilradical of $`\mathfrak q'`$.
Suppose that the compact degrees satisfy $`S=S'+\sum_i S_i`$, with $`S'`$ the outer degree and $`S_i`$ the inner degrees.

For any realizations of the inner standard modules, their exterior tensor product admits a realization
as a module for $`L'`$ such that

```math
\mathcal R_{\mathfrak q'}^{S'}\left(\boxtimes_i A^-(D_i)\right)\simeq A^-(D).
```

**References.**

- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=189), Progress in Mathematics **15**, Birkhäuser (1981), Proposition 6.3.6, Corollary 6.3.10, Lemma 6.3.33(b) and equation (6.5.10) in the proof of Theorem 6.5.9, pp. 350–355, 371–372, 401.
- K. D. Wong and H. Zhang, [*The Unitary Dual of U(n,2)*](https://arxiv.org/pdf/2401.15660v3), International Mathematics Research Notices **2024**, no. 14 (2024), 10678–10707, §2.3, (6)–(7), for the partition of the blocks.

**Lean.** [Assumption (a) – Finite length](../../../lean/Upq/Aq/ChangeChamber.lean#L31 "Upq.Aq.External.finiteCohomology") · [Printed type](../../../lean/verification/axiom-statements.txt#L51) · [Assumption (b) – Induction in stages](../../../lean/Upq/Aq/StandardStages.lean#L19 "Upq.Aq.External.standardStages") · [Printed type](../../../lean/verification/axiom-statements.txt#L55) · [Induction of constituents](../../../lean/Upq/Aq/InductionByStages.lean#L18 "Upq.Aq.External.inductionOfConstituents") · [Three factors](../../../lean/Upq/Aq/Recovery.lean#L29 "Upq.Aq.External.separatedPartition") · [Justification](Justification.md#finite-length-and-induction-in-stages)

### 7. The weakly good and good ranges

**Statement.** (a) Let $`Z`$ be a finite-length module for the Levi subgroup with real infinitesimal character $`\Lambda_Z`$. Suppose that

```math
\langle\Lambda_Z+\rho(\mathfrak u),\alpha^\vee\rangle\geq0
\qquad(\alpha\in\Delta(\mathfrak u)).
```

Then $`\mathcal R_{\mathfrak q}^j(Z)=0`$ for $`j\ne S`$.

(b) Let $`Z`$ be an irreducible Harish–Chandra module for the Levi subgroup.
Suppose that $`\Lambda_Z+\rho(\mathfrak u)\in\rho_N+\mathbb Z^N`$ and

```math
\langle\Lambda_Z+\rho(\mathfrak u),\alpha^\vee\rangle>0
\qquad(\alpha\in\Delta(\mathfrak u)).
```

Then $`\mathcal R_{\mathfrak q}^j(Z)=0`$ for $`j\ne S`$, and $`\mathcal R_{\mathfrak q}^S(Z)`$
is a nonzero irreducible Harish–Chandra module.
If $`Z`$ is unitarizable, so is $`\mathcal R_{\mathfrak q}^S(Z)`$.

**References.**

- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf), Princeton Mathematical Series **45**, Princeton University Press (1995), Definition 0.49 and Theorems 0.46(b), 0.50(a), (b), (c′) and 0.51(b).

**Lean.** [Assumption (a) – Weakly good range](../../../lean/Upq/Aq/OuterRange.lean#L20 "Upq.Aq.External.weaklyGoodVanishing") · [Printed type](../../../lean/verification/axiom-statements.txt#L67) · [Assumption (b) – Good range](../../../lean/Upq/Aq/RangeTheorems.lean#L21 "Upq.Aq.External.good_range") · [Printed type](../../../lean/verification/axiom-statements.txt#L70) · [Justification](Justification.md#good-and-weakly-good-ranges)

### 8. Unitarity in the weakly fair range

**Statement.** Let $`\mathbb C_\lambda`$ be a unitary determinant character of $`L`$. Suppose that

```math
\langle\lambda+\rho(\mathfrak u),\alpha^\vee\rangle\geq0
\qquad(\alpha\in\Delta(\mathfrak u)).
```

Then $`\mathcal R_{\mathfrak q}^S(\mathbb C_\lambda)`$ is either zero or unitarizable.

**References.**

- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf), Princeton Mathematical Series **45**, Princeton University Press (1995), Definition 0.52 and Theorems 0.53(b) and 0.54.

**Lean.** [External assumption](../../../lean/Upq/Aq/WeaklyFair.lean#L126 "Upq.Aq.External.weaklyFair") · [Printed type](../../../lean/verification/axiom-statements.txt#L82) · [Justification](Justification.md#weakly-fair-range)

### 9. Irreducibility in the mediocre range

**Statement.** Let $`L=\prod_{i=1}^k U(p_i,q_i)`$, $`n_i=p_i+q_i>0`$ and $`Z=\boxtimes_i\det^{\lambda_i}`$, with $`\lambda_i\in\mathbb Z`$.
Suppose that for every $`i<j`$,

```math
\lambda_i-\lambda_j\geq-\max(n_i,n_j)-\sum_{i<r<j}n_r.
```

Then $`\mathcal R_{\mathfrak q}^j(Z)=0`$ for $`j\ne S`$, and $`\mathcal R_{\mathfrak q}^S(Z)`$
is either zero or an irreducible Harish–Chandra module.

**References.**

- P. E. Trapa, [*Annihilators and Associated Varieties of A_q(λ) Modules for U(p,q)*](https://www.math.utah.edu/~ptrapa/newestaql.pdf), Compositio Mathematica **129** (2001), 1–45, Theorem 3.1(b)(i), (iv), Definition 3.4 and Lemma 3.5(c).
- A. W. Knapp and D. A. Vogan, Jr., [*Cohomological Induction and Unitary Representations*](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf), Princeton Mathematical Series **45**, Princeton University Press (1995), Proposition 0.43(b) and Theorems 0.44(b) and 0.46(b).

**Lean.** [External assumption](../../../lean/Upq/Aq/Transitivity.lean#L40 "Upq.Aq.External.trapa") · [Printed type](../../../lean/verification/axiom-statements.txt#L88) · [Justification](Justification.md#mediocre-range)

## V. Generalized Blattner formula

Put $`K_L=K\cap L`$, $`U_c=\mathfrak u\cap\mathfrak k`$ and $`U_n=\mathfrak u\cap\mathfrak p`$.
For an irreducible $`K`$-type $`F`$, let $`[Y:F]_K`$ denote its multiplicity in $`Y`$.
Write $`\bigwedge_{-1}V=\sum_j(-1)^j\bigwedge^j V`$ and let $`\langle\ ,\ \rangle_{K_L}`$
denote the inner product of compact characters, extended by additivity.

### 10. Multiplicities and the Euler characteristic

**Statement.** (a) Let $`Z`$ be a Harish–Chandra module for $`L`$, a determinant character on all but at most one Levi factor.
Write $`U_n`$ as a nonempty sum of distinct rectangular spaces $`A\otimes B^*`$ between opposite compact rows in distinct blocks, with $`A`$ earlier than $`B`$.
Each nonzero rectangle occurs once. Zero-dimensional rectangles are allowed. Each row outside the exceptional factor meets at most one rectangle.
Suppose that $`\mathcal R_{\mathfrak q}^j(Z)=0`$ for $`j\ne S`$ and that $`Y=\mathcal R_{\mathfrak q}^S(Z)`$ is Harish–Chandra.
Then, for every irreducible $`K`$-type $`F`$,

```math
\begin{aligned}
 [Y:F]_K
  ={}&\Big\langle F|_{K_L}\otimes\bigwedge\nolimits_{-1}U_c^*,\\
     &\qquad Z|_{K_L}\otimes\det U_n\otimes\mathrm{Sym}(U_n)\Big\rangle_{K_L}.
\end{aligned}
```

(b) Let $`Z`$ be a finite-dimensional Levi module with an integral diagonal eigenbasis. Put

```math
\mathcal E_{\mathfrak q}(Z)=\sum_j(-1)^{j+S}[\mathcal R_{\mathfrak q}^j(Z)].
```

Choose positive compact roots compatible with the block order. Write $`\Delta(U_n)`$ for the weights of $`U_n`$
and $`[e^0]`$ for the constant term. Then, for every irreducible $`K`$-type $`F`$,

```math
\begin{aligned}
 |W_{K_L}|\,[\mathcal E_{\mathfrak q}(Z):F]_K
  ={}&[e^0]\,\mathrm{ch}(Z)\mathrm{ch}(F^*)\\
     &\cdot\prod_{\alpha\in\Delta_K^+}(1-e^\alpha)
       \prod_{\alpha\in\Delta_{K_L}^+}(1-e^{-\alpha})\\
     &\cdot\prod_{\beta\in\Delta(U_n)}\sum_{m\geq1} e^{m\beta}.
\end{aligned}
```

The coordinates of $`\mathrm{ch}(Z)`$ may be assigned to the two compact rows in any order preserving block labels and row sizes.

**References.**

- D. A. Vogan, Jr., [*Representations of Real Reductive Lie Groups*](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190), Progress in Mathematics **15**, Birkhäuser (1981), Corollary 5.4.16, p. 295, Theorem 6.3.12 and (6.3.13), pp. 357–358.
- B. Conrad and A. Landesman, [*Math 210C. Compact Lie Groups*](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=66), Stanford University lecture notes (2018), Theorem 15.3, p. 66.

**Lean.** [Assumption (a) – Multiplicity](../../../lean/Upq/Aq/CompactEuler.lean#L447 "Upq.Aq.External.blattner") · [Printed type](../../../lean/verification/axiom-statements.txt#L97) · [Assumption (b) – Euler characteristic](../../../lean/Upq/Aq/CompactTests.lean#L116 "Upq.Aq.Pf.External.finiteBlattner") · [Printed type](../../../lean/verification/axiom-statements.txt#L116) · [Justification](Justification.md#euler-classes-and-finite-characters)

## VI. Theta correspondence

### 11. The polynomial oscillator representation and theta correspondence

**Statement.** Let $`p,q>0`$, and let $`X`$ be an irreducible Hermitian Harish–Chandra module for $`U(p,q)`$
with infinitesimal character $`\Lambda_X\in\rho_N+\mathbb Z^N`$.
Suppose that the invariant form is positive definite on a specified lowest $`K`$-type of multiplicity one.

1. The [Cartan integration formula](Justification.md#cartan-integration) defines a Haar measure on $`U(p,q)`$.
2. The module $`X`$ admits a globalization of moderate growth to which its invariant Hermitian form extends continuously.
3. For all $`a,b\in\mathbb Z`$ and $`r,s\geq N`$ satisfying $`r-s=a-b`$, the dual pair $`U(p,q)\times U(r,s)`$
   admits a polynomial oscillator representation $`\mathcal P`$ with the [commuting infinitesimal actions](Justification.md#oscillator-hypotheses)
   and vacuum weights $`(a^p,b^q)`$ and $`(0^r,(q-p)^s)`$. Superscripts denote repetition.
4. For every irreducible Harish–Chandra quotient $`Y`$ of the algebraic theta lift
   $`(\overline X\otimes\mathcal P)_{\mathfrak g}`$, the infinitesimal characters satisfy

   ```math
   \Lambda_Y-\frac{q-p}{2}\mathbf 1
   \ \sim\
   \left(\Lambda_X-\frac{a+b}{2}\mathbf 1,\ \rho_{r+s-N}\right),
   ```

where $`\sim`$ denotes equality up to permutation and the subscript $`\mathfrak g`$ denotes coinvariants for the diagonal action.

**References.**

- A. W. Knapp, [*Lie Groups Beyond an Introduction*](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=477), 2nd ed., Progress in Mathematics **140**, Birkhäuser (2002), Theorem 7.39, pp. 459–460, and Proposition 8.19, p. 529.
- J. Bernstein and B. Krötz, [*Smooth Fréchet Globalizations of Harish-Chandra Modules*](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf#page=45), Israel Journal of Mathematics **199** (2014), 45–111, §2.3.1, Lemmas 2.10 and 5.3, Theorem 10.6 and §10.4.
- J. Funke and E. Hofmann, [*The Construction of Green Currents and Singular Theta Lifts for Unitary Groups*](https://arxiv.org/pdf/1903.00262v2#page=38), Transactions of the American Mathematical Society **374** (2021), 2909–2947, Appendix B, (B.1) and Lemmas B.1–B.2.
- A. Paul, [*First Occurrence for the Dual Pairs U(p,q), U(r,s)*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf), Canadian Journal of Mathematics **51** (1999), 636–657, §1, Lemma 2.5 and Theorem 2.11 (Przebinda), pp. 636, 640–642.

**Lean.** [External assumption](../../../lean/Upq/OrdinaryOscillator.lean#L53 "Upq.External.polynomialOscillator") · [Printed type](../../../lean/verification/axiom-statements.txt#L117) · [Convergence and pairing](../../../lean/Upq/OrdinaryOscillator.lean#L59 "Upq.External.ordinaryFock") · [Justification](Justification.md#oscillator-representations)
