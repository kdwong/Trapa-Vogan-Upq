# Deductions from the external theorems

The numbers refer to the [catalogue of assumptions](admissions.md).
Each comparison specifies the hypotheses used in Lean and the passage from the cited theorem to those hypotheses.

| Entry | Mathematical argument |
| --- | --- |
| 1 | [The algebraic pair](#the-algebraic-pair) |
| 2 | [Normalized induction](#the-ordinary-principal-series) and [quotients on chamber walls](#quotients-on-chamber-walls) |
| 3 | [Weyl group invariance](#weyl-group-invariance) |
| 4 | [Existence of the parameters](#existence-of-the-parameters) and [uniqueness](#orientation-and-the-two-multisets) |
| 5 | [Real induction from the block parameters](#real-induction-from-the-block-parameters) |
| 6 | [Finite length and induction in stages](#finite-length-and-induction-in-stages) |
| 7–9 | [Normalization](#normalization-of-cohomological-induction), [good](#good-and-weakly-good-ranges), [weakly fair](#weakly-fair-range) and [mediocre ranges](#mediocre-range) |
| 10 | [Compact multiplicities](#compact-multiplicity-pairing) and [the Euler characteristic](#the-compact-formula) |
| 11 | [Oscillator representations and the invariant integral](#oscillator-representations) |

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
which is the full Lie algebra. Connectedness gives the assertion. $`\square`$

### Algebraic hypotheses

[Entry 1](admissions.md) assumes the existence of all the data in
[the pair](../../../lean/Upq/Statement.lean#L23) simultaneously for each signature.
[Kobayashi, §2.3](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/18-Memoirs92.pdf#page=26)
takes the stated maximal compact subgroup for $`p,q\geq1`$.
[Knapp, Proposition 7.19(a)](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=466)
is the general maximal compactness assertion. Lemma 1 includes the compact and
zero-dimensional cases. Maximality is not a field of the assumed pair.

Take the real coordinate Hopf algebra of $`K`$ and the complexification of Lemma 2.
The matrix coordinate functions give the algebra and coalgebra identifications and
their evaluations on complex points. Differentiating block inclusion gives the Lie
algebra inclusion. Conjugation gives the adjoint coaction and commutes with the two
real structures in the statement. For the required compact Hausdorff group mapping
to the complex points, take $`K`$ with its Borel sets. The map has real image and
all matrix coefficients are continuous. The assumption requires separation and
does not require the map to be injective or to exhaust the real points.

By [Etingof, Theorem 25.17](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=138)
and [§27.3](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=147),
the two highest weights give a simple tensor product with a nonzero vector of
the prescribed diagonal character fixed by both upper unipotent subgroups.
These exhaust the simple compact types. A zero-size factor contributes the trivial type.

The [auxiliary data](../../../lean/vendor/FPP/ClassicalFPP/ExternalUnitarySignatures.lean#L27)
include two rational actions on $`\mathbb C^{pq}`$ and an assignment of a module to
every block datum, irreducible and Harish–Chandra for valid data. The two off-diagonal
actions $`T\mapsto ATB^{-1}`$ and $`U\mapsto BUA^{-1}`$ suffice. The constant assignment
of the trivial line suffices for the modules. No prescribed Langlands parameter
occurs in this requirement. Identifying all these data with the specified algebraic
coordinates is an external construction.

## The ordinary principal series

Let $`p\geq n\geq0`$ be integers. In $`\mathbb C^{p+n}`$ with the standard Hermitian form of signature $`(p,n)`$, pair each negative
coordinate vector $`b_i`$ with a distinct positive coordinate vector $`a_i`$.
Put $`x_i=(a_i+b_i)/\sqrt2`$ and $`y_i=(a_i-b_i)/\sqrt2`$.
A permutation $`\sigma`$ of $`0,\ldots,n-1`$ determines the following nested isotropic subspaces

```math
0=F_0\subset F_1\subset\cdots\subset F_n,\qquad
F_j=\mathrm{span}_{\mathbb C}\{x_{\sigma(k)}:0\leq k<j\}.
```

Thus $`F_j`$ has dimension $`j`$ and the form vanishes on $`F_j\times F_j`$.
Let $`P_\sigma`$ be the subgroup of $`U(p,n)`$ preserving every $`F_j`$.

For $`g\in P_\sigma`$ let $`z_{\sigma(j)}(g)`$ denote its scalar action on the line
$`F_{j+1}/F_j`$. Given angular weights $`\gamma\in\mathbb Z^n`$ and real exponents
$`\nu\in\mathbb R^n`$, write $`I_\sigma(\gamma,\nu)`$ for the Harish–Chandra module
of the normalized principal series induced from the character

```math
\chi_{\gamma,\nu}(g)=\prod_{i=0}^{n-1}
\left(\frac{z_i(g)}{|z_i(g)|}\right)^{\gamma_i}|z_i(g)|^{2\nu_i}.
```

Here $`n`$ denotes the smaller rank $`q`$ in the [catalogue](admissions.md). We also allow an irreducible residual $`U(p-n)`$-module $`L`$. All compact rows are ordered by the standard upper triangular subgroups.

**Lemma 3.** Evaluation at the identity of the normalized principal series with
residual type $`L`$ satisfies [the two defining properties](../../../lean/Upq/Aq/RealInduced.lean#L50).
Conversely, those properties determine the Harish–Chandra module up to isomorphism.

**Proof.** In the left translation convention of
[Vogan, Definition 4.1.3](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=78),
the function transforms on the right by the inverse inducing representation
and inverse half-modulus. The two inversions cancel upon differentiation of left
translation at the identity. For the pair in position $`j`$, numbered from zero,
the restricted roots $`e_i\pm e_l, e_i, 2e_i`$ have multiplicities $`2,2(p-n),1`$.
The half-modulus has radial exponent $`p+n-1-2j`$.
The resulting two [diagonal coefficients](../../../lean/Upq/Aq/PrincipalAction.lean#L20) are

```math
\frac{\gamma_{\sigma(j)}}2\ \pm\
\left(\nu_{\sigma(j)}+\frac{p+n-1-2j}{2}\right).
```

The nilradical acts trivially on the fiber and the residual block acts through $`L`$.
For $`K_M=U(1)^n\times U(p-n)`$, restriction to $`K`$ and compact Frobenius
reciprocity identify the maps from each finite-dimensional rational $`K`$-module $`W`$ with

```math
\mathrm{Hom}_{K_M}\bigl(W,\chi_\gamma\otimes L\bigr).
```

The differentiated condition on this compact Levi is equivalent to group equivariance
by connectedness. Conversely the stated extension and uniqueness of every such map
identify all compact isotypic components with those of the compact picture.
For $`Z\in\mathfrak g`$ and $`k\in K`$, write $`\mathrm{Ad}(k)Z=B+C`$ with
$`B\in\mathfrak p_\sigma`$, the inducing parabolic algebra, and $`C\in\mathfrak k`$.
This is possible by the Iwasawa decomposition. Evaluation $`e`$ satisfies

```math
e(kZv)=d(\chi_{\gamma,\nu}\otimes L\,\delta_{P_\sigma}^{1/2})(B)e(kv)+e(Ckv).
```

Covariance on the intersection makes the expression independent of the splitting.
Thus the compact identification respects the Lie action. Compare
[Vogan, Lemma 4.1.5 and (4.1.13)–(4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=81).
This also explains the normalization of the real inductions in entry 5. $`\square`$

### Principal series hypotheses

[Entry 2(a)](admissions.md) assumes the existence of
[one family](../../../lean/Upq/WeakStandards.lean#L24) for every algebraic pair of ranks
$`p,q`$. In the following discussion $`0\le r\le\min(p,q)`$, $`G_r=U(p-r,q-r)`$ and
$`h_r=p+q-2r`$. Here are the precise choices and their relation to the literature.

1. Choose residual pairs and classes of inducing modules for $`G_r`$. Use the nonzero
   limits of discrete series, including discrete series. For each $`(\gamma,\nu)`$ choose
   an additive functor on the **whole** category of Harish–Chandra modules of $`G_r`$,
   taking the chosen class to Harish–Chandra modules of $`G`$. It must preserve compact
   multiplicities under replacement of $`\nu`$ by zero on that class.
   The construction is normalized induction in [Adams–van Leeuwen–Trapa–Vogan,
   (6.4), pp. 33–34](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=34). A map of inducing modules acts on sections by
   composition, which gives additivity. Choose the order and the isotropic lines
   so that the real exponent is weakly dominant. A signed permutation of the planes
   preserves the paired circles and their characters after relabelling.
   Restriction to $`K`$ gives the assertion on multiplicities by
   [Vogan, Proposition 4.1.12](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=81).
2. When $`q\le p`$, one fixed module at $`r=q`$ must realize all the
   [principal series of type L](../../../lean/Upq/Aq/LanglandsChamber.lean#L30)
   in the indicated order. Take the trivial module of $`U(p-q)`$. Write $`d`$ for the list
   $`\gamma_i/2\pm\nu_i`$ with residual row $`\rho_{p-q}`$. The involution $`\theta`$
   exchanges the two entries of each plane and fixes the residual entries. If
   $`d_i-d_j\in\mathbb Z_{>0}`$ and $`d_{\theta i}\le d_{\theta j}`$, the line of $`i`$
   must precede the line of $`j`$, with the residual space treated as one block.
   This is [(9.1d) and Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51). The comparison with evaluation
   is Lemma 3. Lean proves the [condition on the closed chamber](../../../lean/Upq/Aq/LanglandsChamber.lean#L61),
   including ties. It obtains [arbitrary orders and parameters](../../../lean/Upq/Aq/AllPrincipal.lean#L14)
   by tensoring with finite-dimensional representations.
3. On each real coroot where the parameter vanishes, require the shifted character
   to take value $`+1`$ on the corresponding element of order two. The irreducible
   quotient must then exist, be unique up to isomorphism and contain every lowest
   $`K`$-type. These are [Theorem 6.1 and Proposition 6.6(2)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32).
   The residual choice ensures weak imaginary dominance and excludes a compact
   simple imaginary zero. For the real roots see the calculation below.
4. For every $`\nu_i=0`$ a single inner module, depending only on $`\gamma_i`$ and
   the residual module, must give the induction in stages after deletion of $`i`$.
   Put that zero last and induce first to $`G_{r-1}`$. This is permitted by the
   independence of weakly dominant orders in [(6.4)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=34).
   When the shifted sign is $`-1`$, apply the character identity on p. 34 **in this
   inner group**. The one split direction becomes compact after the Cayley
   transform. The resulting nonzero terms are limits of discrete series. The
   inner module is unitary, hence the sum is direct. It is nonzero by the compact
   picture. The same splitting must work for every choice of the other exponents.

**Real roots.** The [real roots](../../../lean/Upq/RealCoroots.lean#L14) are the differences
of the two axes of a single plane. The pairing is $`2\nu_i`$ and the element at $`-1`$
is $`-I`$ on that plane. The imaginary half-sum has no component on the plane.
In [(9.3e)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=52) each other plane contributes two complex root pairs and
each unpaired axis one. Changing the ordering changes each signed contribution by
an even integer. Lean proves the [sign](../../../lean/Upq/RealCoroots.lean#L57)
$`(-1)^{\gamma_i-h_r}`$ and the [equivalence of the regularity conditions](../../../lean/Upq/RealCoroots.lean#L76).

The simultaneous choice of the functors, the comparison with algebraic evaluation
and the inner isomorphisms are external. The axiom requires only a class closed
under these decompositions. It does not characterize all limits of discrete series.
For $`q>p`$ the leading principal series is not required. For $`r>\min(p,q)`$ the class
can be empty and the functor zero, since subtraction of ranks then truncates at zero.

### Quotients on chamber walls

**Entry 2(b).** If $`U=I_\sigma(\gamma,0)`$, $`X`$ is any irreducible
Harish–Chandra subquotient of $`U`$ and $`\mu`$ is a lowest $`K`$-type of $`X`$, then
$`\mu`$ is a lowest $`K`$-type of $`U`$. This is the entire
[zero-exponent assumption](../../../lean/Upq/WallTypes.lean#L16).

**Proof.** Let $`\Lambda`$ be the discrete parameter of the inducing character of
$`M=U(1)^n\times U(p-n)`$, trivial on the last factor. The induction $`U`$ is $`I(\Lambda,0)`$.
Choose a real continuous parameter away from the odd real coroot hyperplanes.
By [Proposition 6.6(1)–(2)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=35)
and independence of the restriction to $`K`$, the lowest types of $`U`$ form the set $`L(\Lambda)`$.
Write $`L(\Lambda)=\{\mu_1,\ldots,\mu_r\}`$. The [identity following Theorem 21.2, p. 149](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=149)
gives, in the Grothendieck group,

```math
[I(\Lambda,0)]=\sum_{i=1}^r[I(\Lambda_i,0)],
```

where $`\Lambda_i`$ is the final discrete parameter corresponding to $`\mu_i`$.
By [Proposition 6.6(3)–(4)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=36)
each summand is irreducible and has $`\mu_i`$ as its unique lowest type.
Thus $`X\simeq I(\Lambda_i,0)`$ for some $`i`$, and $`\mu=\mu_i\in L(\Lambda)`$. $`\square`$

For induction from discrete series in general, see
[Afgoustidis, proof of Lemma 4.2, p. 566](https://arxiv.org/pdf/1510.02650#page=10),
who cites [Knapp, Theorem 15.9](https://press.princeton.edu/books/paperback/9780691090894/representation-theory-of-semisimple-groups).
The norm is the one in [Vogan, Definition 5.4.18](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=160).

**Proof of the quotient assertion in entry 2.** By [entry 2(a)](#principal-series-hypotheses), when an odd real
coroot has zero exponent, split off its inner induction and restrict the quotient
map to a summand on which it is nonzero. The restriction is still onto by
irreducibility. The same summand embeds as a direct summand after all exponents
are set to zero. Repeat with one fewer split coordinate. At termination, choose
a simple quotient of the resulting summand at zero and a lowest type of that
quotient. The external premise makes it lowest in the entire unitary induction.
Compact multiplicities do not change with the exponents. Thus this type is
lowest both in the original module and in the last summand, and Proposition 6.6(2)
puts it in the given quotient. This is the
[induction on the split rank](../../../lean/Upq/WallTypes.lean#L46).
The [quotient theorem](../../../lean/Upq/ParabolicParameters.lean#L10) implies
[generation by lowest types](../../../lean/Upq/ParabolicParameters.lean#L33)
by passing to a simple quotient annihilating any proposed proper submodule
containing all these types. $`\square`$

### Weyl group invariance

**Entry 3(a).** Fix a standard parameter for a quasisplit Levi subgroup $`L`$.
For each choice of the [induction coordinates](../../../lean/Upq/Aq/ChangeChamber.lean#L24)
and each realization of the principal series with one sign,
there must be a realization in the same coordinates with either prescribed sign
and the same multiset of irreducible Harish–Chandra factors.

**Entry 3(b).** For every normalized [minimal principal series](../../../lean/Upq/Aq/StandardRealization.lean#L26)
with integral angular weights, arbitrary real exponents and a simple compact residual type,
one may reverse the exponents without altering the multiset of irreducible factors.
The two realizations may use different bases of isotropic lines.

**Proof of the character comparison.** Exchanging the two isotropic lines in every
hyperbolic plane fixes each paired circle and every unpaired direction. This element
of the restricted Weyl group reverses the split character and fixes the residual
compact representation. Apply [Vogan, Theorem 4.1.4](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=78)
in $`L`$ and in $`G`$, respectively. Lemma 3 identifies the convention for evaluation.
This argument gives equality of composition factors, including multiplicities.
It gives no isomorphism between the two full modules in general. $`\square`$

## Normalization of cohomological induction

**Convention for entries 4–10.** Let $`\mathfrak q=\mathfrak l+\mathfrak u`$
be the block upper triangular parabolic and put $`K_L=K\cap L`$,
$`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$.
Write $`\mathcal R^j_{\mathfrak q}Z`$ for normalized right induction.
Inflate $`Z`$ trivially on the radical, tensor with
$`\det\mathfrak u`$, coinduce from $`\mathfrak q`$ with the $`K_L`$-finite
condition and take the $`j`$th right derived Zuckerman functor.
These are [the operations used here](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L216).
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
and [Lemma 6.2.12](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=178).

**Lemma 4 (the character shift).** Suppose block $`i`$ has size $`n_i`$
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

## The block labels

**Definitions for entries 4–6.** Write $`N=p+q`$. A datum $`D`$ for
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
odd. These are all possibilities. Both prescribed compact rows below must be dominant. Each exponent contributes the two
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

### Existence of the parameters

The conventions for blocks are those of [Wong–Zhang, Definitions 2.1, 2.2 and
2.5, and Example 2.4](https://arxiv.org/pdf/2401.15660v3#page=3). Entry 4(a) concerns the embedding into the standard module. The block description is a deduction.

**The standard submodule.** Fix an irreducible Harish–Chandra module $`X`$ with
real infinitesimal character. [The first assertion](../../../lean/Upq/Aq/ThetaClassification.lean#L20)
requires a $`\theta`$-stable parabolic with quasisplit Levi
$`L=\prod_k U(r_k,s_k)`$, a maximally split Cartan $`TA`$ of $`L`$, an integral
character of $`T`$, real split differentials and a fine compact type as follows.
List the nonempty factors in order of **increasing** compact parameter, so
each compact row reads the indices in reverse order. Set $`n_k=r_k+s_k`$ and put

```math
d_k=\sum_{j<k}n_j-\sum_{j>k}n_j,\quad
z_k=\tfrac12(a_k+b_k),\qquad c_k=z_k+\tfrac12 d_k .
```

Here $`a_k,b_k`$ are integers. A paired circle has weight $`a_k+b_k`$.
On an unpaired upper or lower axis the weight is $`a_k`$ or $`b_k`$ respectively
and equals $`z_k`$. Thus $`a_k=b_k`$ on an unequal factor. The matrix algebra
of the residual directions is commutative, the $`c_k`$ strictly increase, and
the real logarithmic differentials in submodule order are
$`-u_{k,1}\le\cdots\le-u_{k,\min(r_k,s_k)}\le0`$.
These are [the Cartan conditions](../../../lean/Upq/Aq/FineCartan.lean#L16).

A fine type in this assertion has integral upper and lower rows $`x,y`$ on each
factor. Under every independent permutation within the two rows the restriction
to the paired and unpaired circles just described is unchanged. On the original
pairs $`x_i-y_i\in\{0,1,-1\}`$. There must be a dominant type $`\mu`$ occurring in
$`X`$ with each entry taken from its corresponding row after adding
$`2\rho(\mathfrak u\cap\mathfrak p)`$. Finally, $`X`$ must embed in the **full**
middle-degree right induction from the negative principal series of $`L`$.

**Comparison with Vogan.** [Definitions 6.5.1–2](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=208)
use a fine character $`\delta`$ and require strict dominance of its differential
plus $`\rho(\mathfrak u)`$. For each unitary factor the centralizer of the split
torus in the compact group consists of paired circles and the residual unitary
group. [Definition 4.3.5](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=95) gives the commutativity condition.
By Definition 4.3.8 the differential of $`\delta`$ vanishes on the derived part
of the Cartan. On a factor it is therefore a multiple $`z_k`$ of trace, giving
weight $`2z_k`$ on paired circles and $`z_k`$ on a residual circle. If the latter
is absent, choose any integral splitting of $`2z_k`$. The restricted Weyl group
permutes the paired circles and exchanges the two axes of each plane. It fixes
this character. By [Theorem 4.3.16(a)–(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=96) the restriction of
the chosen fine type consists of that orbit. In particular each compact Weyl
translate of its highest weight restricts as required. The real rank-one
generator in Definition 4.3.9 acts, up to sign, by the difference of the two
weights. This gives the stated three values.

The [canonical data and reality of the differential](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=158)
are given by Definition 5.4.8 and Corollaries 5.4.9 and 5.4.13.
Choose a negative chamber as in Definition 6.5.2.
[Lemma 6.5.4](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=209) gives the indicated compact shift.
[Theorem 6.5.12(a)–(b)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=214), with Definition 6.5.11,
places $`X`$ in the standard module with that type. At this point the assertion
only asks for occurrence of $`\mu`$. The minimum of $`\|\mu+2\rho_K\|^2`$ is
proved separately in Lean. This avoids identifying the two notions of lowest
type on a reducible module discussed on [p. 297](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=160).

**Realization of the principal series.** Use the two isotropic vectors of
Lemma 3 in opposite places in each ordered factor, with the unpaired direction,
if present, in the middle. The form has the anti-diagonal Gram matrix.
Two orthonormal bases for the positive definite compact metric with this
same signature form differ by a compact transformation of the factor. Write $`v_k`$ for the row with first entries $`u_{k,i}/2`$, their
negatives in reverse order at the end, and zero on a residual axis. The
[character of the inducing line](../../../lean/Upq/Aq/ThetaInduction.lean#L46)
has diagonal differential

```math
z_k\mathbf 1 \ \pm v_k+\rho_{n_k}.
```

The minus sign is Vogan's submodule choice. The two diagonal entries of
a pair sum to $`2z_k`$. Their difference includes the half-modulus of Lemma 3.
Interchanging the two signature rows handles a larger lower row. Evaluation
in that lemma realizes the compact restriction of coinduction through the
degree-zero Zuckerman functor. Normalized inflation, finite coinduction and
derived Zuckerman induction then give the [full standard module](../../../lean/Upq/Aq/ThetaInduction.lean#L64).
The simultaneous choice of algebraic coordinates and all these realizations
is part of the external assertion. The book does not formulate these choices
in terms of rational coactions.

**Two further premises.** The proof of the block description also uses
[the comparison of the Levi principal series](#weyl-group-invariance) in entry 3(a)
and [finite length in each degree](#finite-length-and-induction-in-stages) in entry 6(a).

**Proof of existence in block coordinates.** The [fine type conditions](../../../lean/Upq/Aq/FineCartan.lean#L49)
force the entries on each row to be constant by permuting one entry at a time.
[Choosing these constants](../../../lean/Upq/Aq/FineRestriction.lean#L81)
as $`a_k,b_k`$ leaves the entire inducing character unchanged. The difference
$`a_k-b_k`$ is zero or $`\pm1`$. The sign determines the orientation.
Lean [forms the blocks](../../../lean/Upq/Aq/ThetaWeights.lean#L41) with
doubled contents $`a_k+b_k+d_k`$ and exponents $`t_{k,i}=u_{k,i}/2`$.
The [infinitesimal character](../../../lean/Upq/Aq/StandardSpectrum.lean#L14)
has entries $`c_k\pm t_{k,i}`$ and $`c_k`$ on an unpaired axis. The
[compact norm bound](../../../lean/Upq/Aq/SeriesLowest.lean#L56) shows that
$`\mu`$ is lowest in $`X`$.

The two Levi principal series have the same composition factors, hence the
same Euler characteristic after induction. A simple factor containing $`\mu`$
can contribute only in the [middle degree](../../../lean/Upq/Aq/ChangeChamber.lean#L47).
Thus the [change of chamber](../../../lean/Upq/Aq/ChangeChamber.lean#L59)
preserves this factor. The [positive realization](../../../lean/Upq/Aq/ThetaSeries.lean#L43)
is precisely the one in the definition of the label. $`\square`$

### Orientation and the two multisets

For a label $`D`$ let $`P(D)`$ be the multiset of pairs $`(2c,t)`$ for $`t>0`$.
Delete one place on each row of the block for each such pair and discard
empty blocks. Denote the remaining blocks, with their contents, shapes,
orientations and zero exponents, by $`T(D)`$.

**Entry 4(b).** Let $`X,Y`$ be irreducible Harish–Chandra modules for the
same group and let $`d,e`$ be valid ordered data
[designating](../../../lean/Upq/Aq/DesignatedType.lean#L11) them.
The [assumed equivalence](../../../lean/Upq/Aq/RestoreLabels.lean#L23)
is that $`X\simeq Y`$ if and only if the following hold.

1. There is a bijection of the strictly positive slots preserving the characters
   $`z\mapsto(z/|z|)^{2c}|z|^{2t}`$ as functions on $`\mathbb C^\times`$.
2. There are two valid [residual data](../../../lean/Upq/Aq/ResidualBlocks.lean#L17)
   of the same signature, obtained by the deletion above in the original order,
   with equal prescribed lowest weights.

[Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32)
classifies genuine Langlands parameters up to conjugacy. [Proposition 6.6(3)–(5)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=36)
describes the tempered case at zero. [Vogan, Theorem 1.2](https://math.mit.edu/~dav/khatHOWE2.pdf#page=3)
gives the bijection between irreducible tempered modules of real infinitesimal
character and their lowest compact types.
Applying these results requires identifying the ordinary inducing characters
and the residual tempered representation of the designated constituent.
That identification remains external. In block notation the necessary assertion
is precisely the orientation rule at the
[end of Wong, Example 4.9](https://arxiv.org/pdf/2210.08684v3#page=14), together with the identification
of the designated factor [before Wong–Zhang, Example 2.6](https://arxiv.org/pdf/2401.15660v3#page=7).
The rule is stated there as a consequence of the calculation of the
$`R`$-group. Langlands uniqueness alone does not identify a subquotient of a
given cohomologically induced module.

**Proof of uniqueness in block coordinates.** Restrict each character first to the unit circle
and then to the positive real axis. This recovers $`2c`$ and $`2t`$.
[Lean proves](../../../lean/Upq/Aq/PositiveCharacters.lean#L29)
that the bijection is equivalent to equality of $`P`$. For a datum with zero
continuous parameter the prescribed compact weight determines the datum.
The [residual comparison](../../../lean/Upq/Aq/LanglandsEquivalence.lean#L22)
therefore gives exactly equality of $`T`$.

To compare with the cited orientation rule, at any fixed content the number
of positive pairs determines how many positions to restore to both rows.
If the content survives, the residual block fixes its orientation.
Otherwise both original rows had the same size and all exponents were
strictly positive. Parity determines the shape, leaving a choice only on
a parallelogram. These are precisely the independent reversals allowed by
Wong. In particular a single zero in a parallelogram prevents reversal.
The [equivalence with this rule](../../../lean/Upq/Aq/LanglandsEquivalence.lean#L34)
is proved in Lean. $`\square`$

### Real induction from the block parameters

Suppose every lower position is paired and $`h=p-q`$. The
[real-induction theorem](../../../lean/Upq/Aq/MethodII.lean#L21) allows
parallelograms and a nontrivial residual compact factor. For each pair at
content $`c`$ and exponent $`t`$, define

```math
\gamma_i=2c,\qquad b_i=2t,\qquad
\chi_i(z)=(z/|z|)^{\gamma_i}|z|^{b_i}.
```

This is $`J_1(2c;2t)`$ in [Wong–Zhang, §2.2](https://arxiv.org/pdf/2401.15660v3#page=7).
If $`c'_1>\cdots>c'_h`$ are the unpaired contents, put
$`\kappa_j=c'_j-(\rho_h)_j`$. The compact factor is the simple $`U(h)`$-type
of highest weight $`\kappa`$. The conclusion of the real-induction theorem uses the quotient order.

**Entry 5.** The external premise
[identifies the full negative standard module](../../../lean/Upq/Aq/StandardRealization.lean#L19).
For any standard datum, any bijection of the ordered real inducing lines with
the Cartan axes satisfying the [comparison conditions](../../../lean/Upq/Aq/CommonRefinement.lean#L18),
and any realization of the simple compact type, the same module must admit
evaluation as a normalized real induction in the indicated order. The comparison
is formulated for matched real differentials $`w_i=2\nu_i`$. In the application
$`w_i=-b_i`$. This is an isomorphism assertion for full modules, with the
evaluation properties of Lemma 3. Its derivation from the following classical
results remains external.

**Matching of the parameters.** Let $`\theta`$ interchange the axes of each pair and fix
the residual axes. The bijection must respect this involution. Write $`\ell`$ for position
in the [parabolic order](../../../lean/Upq/Aq/RealAxes.lean#L24), treating the residual
space as a single position. The differential $`\Gamma`$ has entries
$`(\gamma_i+w_i)/2,(\gamma_i-w_i)/2`$ on the ordered pair and
$`\kappa_j+(\rho_h)_j`$ on each residual axis. The residual entries strictly decrease.
The [order condition](../../../lean/Upq/Aq/CuspidalParameter.lean#L22) is

```math
\Gamma_i>\Gamma_j,\quad\Gamma_{\theta i}\leq\Gamma_{\theta j}
\quad\Longrightarrow\quad \ell(j)<\ell(i).
```

The reversal of the last inequality relative to (9.1d) is required because
the submodule realization uses the opposite parabolic. The comparison imposes
this implication for all positive differences. Equation (9.1d) needs only integral ones.

**Comparison of the two constructions.**

1. [Vogan, Proposition 6.6.2(a)–(c)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=217) gives the continuous
   parameter and the compact character $`\delta\otimes\det(\mathfrak u\cap\mathfrak p)`$
   on the compact Cartan. On the paired lines the two noncompact shifts add to
   $`d_k`$. The angular weight is $`a_k+b_k+d_k=2c_k`$. On the residual axes the
   imaginary roots belong to the compact group $`U(h)`$, so the differential
   of its ordinary highest weight is the imaginary parameter minus $`\rho_h`$.
   This explains both the [angular character and the residual weights](../../../lean/Upq/Aq/CuspidalWeight.lean#L16).
2. The Levi in [Adams–van Leeuwen–Trapa–Vogan, (9.3a)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=52) is
   $`Z_G(T^0)=U(1,1)^q\times U(1)^h`$. The original quasisplit Levi may properly contain this centralizer.
   Refine each factor into the two-dimensional weight spaces of the paired
   circles and the one-dimensional spaces of the remaining circles.
   Use [Theorem 9.4](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=54) in each original factor and again in $`G`$,
   always in its right-derived, submodule form. On the original factor the
   imaginary root system is empty. On $`G`$ the unpaired entries have strictly
   decreasing imaginary parameter and determine the compact positive roots.
   The [order of the refined blocks](../../../lean/Upq/Aq/SplitRoots.lean#L39)
   satisfies (9.3b) in both applications. In fact the inequalities are
   verified even for positive nonintegral differences. The opposite minimal
   parabolics satisfy (9.1d) and (9.3g). Hence the negative sign uses
   [(9.3i)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=53), including zeros.
3. Write $`\Gamma`$ for the differential on the ambient Cartan and $`\Gamma_L`$
   for the differential inside the original Levi. On the common refinement
   subtract half the radical trace as in (9.3d)–(e). Denote the full and
   inner refined traces on an axis by $`d_{\mathrm{ref}}`$ and $`d_{\mathrm{in}}`$.
   Lean proves the [identity](../../../lean/Upq/Aq/RefinedRoots.lean#L41)

   ```math
   \Gamma-\tfrac12 d_{\mathrm{ref}}=\Gamma_L-\tfrac12 d_{\mathrm{in}}.
   ```

   The adjusted sums on a pair are $`a_k+b_k-d_{\mathrm{in}}`$, the differences
   are $`w_i`$, and a fixed upper axis has weight $`a_k-\min(r_k,s_k)`$.
   The compact tori are connected, so the integral weights identify the
   characters. The common split torus is a product of positive real lines.
   The difference on each pair therefore determines its full radial character.
4. The inner inductions are concentrated by Theorem 9.4. The determinant
   of the full radical is the product of the two determinant twists.
   [Vogan, Corollary 6.3.10](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=189) composes the right inductions.
   The equality of degrees is

   ```math
   \binom p2+\binom q2=S+\sum_k\left(\binom{r_k}2+\binom{s_k}2\right).
   ```

   [Theorems 9.2 and 9.4](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51) now identify the result with
   real induction. Their comparison uses [Knapp–Vogan, Theorem 11.129](https://doi.org/10.1515/9781400883936),
   Chapter XI, pp. 708–710, for the corresponding Borels. Theorem 11.129
   alone does not identify the larger quasisplit Levi or its rational realization.

For the passage from the negative to the positive real principal series, one also uses [entry 3(b)](#weyl-group-invariance).

**Proof of the real-induction theorem.** Lean [orders the axes and matches the differential](../../../lean/Upq/Aq/CuspidalParameter.lean#L60),
proves [dominance and integrality](../../../lean/Upq/Aq/CuspidalWeight.lean#L59)
of $`\kappa`$, and [checks the refined conditions](../../../lean/Upq/Aq/CommonRefinement.lean#L32).
The [change of chamber in entry 4(a)](#existence-of-the-parameters)
places the designated simple factor in the negative standard module.
Apply the two premises in succession. The first identifies this entire module
at $`w=-b`$. The second puts its simple factor in the real series at $`b`$.
If the residual contents are $`\rho_h`$, the compact factor is trivial.
In the case without parallelograms, take the angular weights in decreasing order
and let $`\sigma`$ put the nonnegative exponents in decreasing order. The
[specialization to any realization](../../../lean/Upq/Aq/MethodII.lean#L49)
permits arbitrary orders among equal exponents, including zero. $`\square`$

### Finite length and induction in stages

**Entry 6(a).** For any [block induction coordinates](../../../lean/Upq/Aq/ChangeChamber.lean#L31),
any simple Harish–Chandra module for the Levi subgroup and any nonnegative degree,
the normalized right induction in that degree must have a composition series
with simple Harish–Chandra factors. There is no dominance hypothesis.
Apply [Vogan, Lemma 6.3.33(b), pp. 371–372](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=197)
with the [normalization of Lemma 4](#normalization-of-cohomological-induction).
The additional module in the statement of Vogan's lemma can be taken to be the trivial line.

**Entry 6(b).** Fix any $`\theta`$-stable
outer block parabolic, coordinates on each Levi factor and an ordered
partition of the fine factors into consecutive groups. Suppose the ambient
and inner [standard data](../../../lean/Upq/Aq/ThetaData.lean#L73) satisfy the
quasisplit, fine type, dominance and chamber conditions of entry 4(a).
Require exact equality of the [ordered lists](../../../lean/Upq/Aq/NestedData.lean#L38)
of signatures, integral determinant weights $`a_k,b_k`$ and split differentials
$`u_{k,i}`$ in each group. Let $`S`$ and $`S'`$ be the fine and outer compact
degrees and $`S_i`$ the inner compact degrees. Assume $`S=S'+\sum_i S_i`$.
For **every** realization $`Y_i`$ of each full negative inner standard module
there must exist an outer coefficient $`W`$ realizing their algebraic tensor
product and a full negative standard module $`A`$ for $`G`$ with

```math
\mathcal R_{\mathfrak q'}^{S'}W\simeq A .
```

The [tensor identification](../../../lean/Upq/Aq/ProductSubquotient.lean#L14)
intertwines the matrix units of each factor. Connectedness of the compact
Levi identifies the rational compact actions. This is the entire
[induction-in-stages premise](../../../lean/Upq/Aq/StandardStages.lean#L19).
There is no chosen simple constituent in it.

**Derivation from transitivity.** For the inner inductions the compact parameter is strictly
dominant across the corresponding fine blocks. The initial character is fine
and the split parameter is in the negative chamber, as in
[Vogan, Definitions 6.5.1–2](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=208).
Equation [(6.5.10), p. 401](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=212), in the proof of Theorem 6.5.9,
gives concentration for each full inner standard construction.
[Corollary 6.3.10, p. 355](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=189) then gives transitivity of
normalized right induction once the inner induction has been identified with the exterior tensor product.

Two comparisons are implicit in applying this result. First conjugate
the ordered Cartan bases by the compact Levi as in entry 4(a). The two
determinant twists multiply because the radical is the direct sum of
the outer radical and the inner radicals as a fine Levi module.
Second take the exterior tensor product of the inner complexes. For finite
coinduction, a central element of the compact fine Levi, strictly positive
on its radical, acts by a scalar on each initial principal series.
In the Poincaré–Birkhoff–Witt expansion of the opposite radical a fixed
central weight therefore sees only finitely many monomials. Taking compact-finite
vectors gives the algebraic tensor product across factors. For each compact
test type, the relative cochains of the product are the tensor product
complex of the individual cochains, by the exterior powers of a direct sum
and compact equivariance in each variable. Künneth over $`\mathbb C`$ gives
the tensor product in degree $`\sum_i S_i`$ and zero elsewhere. The maps commute
with the separate factor actions. The product comparison and its compatibility
with the specified coordinates remain external to Lean. Corollary 6.3.10
only asserts transitivity under the inner vanishing hypothesis.

### Induction of the designated constituents

The [general theorem](../../../lean/Upq/Aq/InductionByStages.lean#L18)
allows any number of consecutive groups of blocks. Let
$`\mathfrak q=\mathfrak l+\mathfrak u`$ be the fine parabolic and
$`\mathfrak q'=\mathfrak l'+\mathfrak u'`$ the grouped one. Within each group
the local label is obtained by subtracting $`\rho(\mathfrak u')`$ from each
content and retaining every exponent, shape and orientation.
The lowest rows differ by $`2\rho(\mathfrak u'\cap\mathfrak p)`$.
See the [two half-sums](dependence.md#the-shift-in-entry-6).

**Proposition.** Assume that the ambient and local labels are valid and that all signed coordinates in each group
are strictly larger than those in every later group. Let $`Z`$ be a simple
Harish–Chandra module of the outer Levi. For each factor suppose that its
given simple module $`T_i`$ has the shifted local label and that the
[evaluation map](../../../lean/Upq/Aq/FactorIntertwiners.lean#L82)
from $`T_i`$ tensored with its multiplicity space in $`Z`$ is bijective.
Then the middle-degree induction of $`Z`$ has a simple Harish–Chandra subquotient
with the original label, including every split exponent and every orientation.

**Proof.** The [matching of the normalized inducing characters](../../../lean/Upq/Aq/NestedData.lean#L83)
and the [addition of the compact degrees](../../../lean/Upq/Aq/NestedDegree.lean#L71)
verify the hypotheses of entry 6(b).

By the change of chamber each $`T_i`$ is a subquotient of $`Y_i`$.
Consequently $`Z`$ is a [subquotient of the product](../../../lean/Upq/Aq/ProductSubquotient.lean#L43).
Lean proves [weak goodness of that product](../../../lean/Upq/Aq/StandardStages.lean#L28)
and of [each subquotient](../../../lean/Upq/Aq/FactorCentral.lean#L75).
[Entry 7(a)](#good-and-weakly-good-ranges) and the long exact sequence therefore carry this subquotient
to middle degree.

The [shifted compact type occurs](../../../lean/Upq/Aq/ShiftedOccurrence.lean#L34)
in $`\mathcal R^{S'}_{\mathfrak q'} Z`$ by the highest weight calculation on relative
cochains. The [selection argument](../../../lean/Upq/Aq/StandardStages.lean#L42)
takes a simple subquotient containing this type. It is also a subquotient of
$`A`$. The bound in entry 4(a) makes the type lowest there, and the change
of chamber recovers the entire prescribed label. These steps are proved
in Lean, including occurrence of the type and identification of the constituent.

This proves the proposition. $`\square`$

**Three Levi factors.** In the [application](../../../lean/Upq/Aq/Recovery.lean#L29)
the outer Levi is $`U(0,m)\times U(p,q)\times U(0,m)`$ in $`U(p,q+2m)`$, with
$`m>0`$ and $`N=p+q>0`$. The exterior factors have characters $`\det^M`$ and $`\det^{-M}`$.
Choose a positive integer $`M`$ so that every signed coordinate in the middle factor
is of the form $`x+(1-N)/2`$ with $`x\in\mathbb Z`$ and
$`-M<x<M+N-1`$, as in the [separation hypothesis](../../../lean/Upq/Aq/Exterior.lean#L18).
The three shifts of doubled contents are $`N+m,0,-(N+m)`$ by Lemma 4.
The smallest shifted entry in the first factor is $`M+(N+1)/2`$ and the largest in the
last factor is $`-M-(N+1)/2`$. The middle entries lie strictly between $`-M-(N-1)/2`$
and $`M+(N-1)/2`$. This gives [strict separation](../../../lean/Upq/Aq/SignedSeparation.lean#L67).
When the outer induction is irreducible the selected simple subquotient is isomorphic to it.

## Vanishing, irreducibility and unitarity

### Good and weakly good ranges

**Entry 7(a).** For every $`\theta`$-stable outer block parabolic and any
coefficient $`W`$ of finite length for the actions of the matrix units,
suppose the center of each factor's enveloping algebra acts by a single real infinitesimal character
$`\Lambda_i`$. Require

```math
(\Lambda_i)_a+\rho(\mathfrak u')_i\ \ge\
(\Lambda_j)_b+\rho(\mathfrak u')_j
\qquad(i<j,\ \text{all }a,b).
```

Then $`\mathcal R^k_{\mathfrak q'} W=0`$ for $`k\ne S'`$.
This is [Knapp–Vogan, Definition 0.49 and Theorem 0.50(a)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31).
The [length condition](../../../lean/Upq/Aq/FactorCentral.lean#L71)
uses the free algebra on all matrix units. Its invariant subspaces are
exactly the Lie submodules, and these are compact-stable by connectedness
and local finiteness. The enveloping algebra of the Levi is the tensor
product of the factor algebras. Thus the prescribed scalar actions give
one infinitesimal character. The hypothesis allows equality and does not
require irreducibility.

**Entry 7(b).** Consider the [functional on the Levi enveloping algebra](../../../lean/Upq/Aq/MiddleGood.lean#L25).
Order a Poincaré–Birkhoff–Witt basis with negative root vectors first,
then diagonal elements, then positive root vectors in the specified
within-block orders. Every central element has weight zero. Every
monomial of weight zero containing any root vector begins with a
negative root vector, so its value under the functional is zero. On a
diagonal monomial the successive left eigenvalue identities and the
value one at the identity give evaluation at the prescribed weight.
Consequently its restriction to the center is precisely the
Harish–Chandra projection evaluated at that weight. This argument does
not require a highest vector in the inducing representation. By Lemma 4,
the shifted entries are $`f_i+(1-p-q)/2`$. Thus the strict inequalities
test every root of $`\mathfrak u`$. Apply [Knapp–Vogan, Definition 0.49,
Theorems 0.50(a),(b),(c′) and 0.51(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31).
Theorem 0.50(b) transfers unitarity from the left functor to the right one.
Theorem 0.46(b) gives finite length. The conclusions hold for every module
isomorphic to the middle-degree induction. The integrality hypothesis belongs
to the statement in Lean. The strict good-range theorem applies also to
nonintegral infinitesimal characters.

### Weakly fair range

**Entry 8.** The restriction of $`\rho_{\mathfrak l}`$ to the Levi
center vanishes. For an integral determinant line with differential
$`\lambda`$ the [weakly fair test](../../../lean/Upq/Aq/WeaklyFair.lean#L40)
is therefore exactly the test on $`\lambda+\rho(\mathfrak u)`$ in
[Knapp–Vogan, Definition 0.52](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33).
The line is unitary since the determinants have modulus one. Apply
[Theorem 0.54](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=34)
and transport the invariant positive form through the middle-degree
isomorphism of Theorem 0.53(b). Differentiating invariance for
$`\mathfrak u(p,q)`$ and extending sesquilinearly gives adjoint
$`X\mapsto JX^*J`$. On the zero module positivity is vacuous.

### Mediocre range

**Entry 9.** The columns are nonempty and the row totals give the ambient signature.
The determinant exponents are integral, so the character is unitary.
The [ordering test](../../../lean/Upq/Aq/Transitivity.lean#L15) is
[Trapa, Lemma 3.5(c)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=7), including the sum of the sizes of
all intervening blocks. By [Definition 3.4](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=6) this gives
the irreducibility of the generalized Verma modules for every real
deformation parameter $`t\ge0`$.

Apply [Theorem 3.1(b)(i),(iv)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5).
Here one must transfer vanishing in **each** degree from left induction
$`\mathcal L_j`$ to right induction. Write $`h`$ for the compact-finite
Hermitian dual. For the unitary line $`Z`$, $`Z^h\simeq Z`$ and

```math
\mathcal R^j Z \simeq \mathcal R^j(Z^h)\simeq(\mathcal L_j Z)^h
\qquad(0\le j\le 2S)
```

by [Knapp–Vogan, Proposition 0.43(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=25)
and [Theorems 0.44(b) and 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26).
Here complex conjugation interchanges $`\mathfrak q`$ and its opposite.
The line $`\det\mathfrak u`$ is unitary on $`L`$, so its Hermitian dual gives the
same twist on the right.
The finite-length Harish–Chandra modules are admissible, so double Hermitian duality
recovers the original module on each compact type and preserves simplicity.
The relative complex ends at $`\dim(\mathfrak k/\mathfrak k_L)=2S`$.
This gives concentration and simplicity when the middle degree is nonzero.

## Euler classes and finite characters

Write $`[A]`$ for the class of a finite-length module in the free
abelian group on simple isomorphism classes, with composition
multiplicities. Write $`K_L=K\cap L`$, $`U_c=\mathfrak u\cap\mathfrak k`$
and $`U_n=\mathfrak u\cap\mathfrak p`$. In entry 10 use the single
convention

```math
\mathcal E_{\mathfrak q}(Z)=
\sum_{j=0}^{2S}(-1)^{j+S}[\mathcal R^j_{\mathfrak q} Z].
```

For finite-dimensional $`Z`$ the [relative complex](../../../lean/Upq/Aq/BoundedInduction.lean)
bounds the degree and the [existence theorem](#existence-of-the-parameters) from entries 3(a), 4(a) and 6(a) gives [finitely many possible lowest compact types](../../../lean/Upq/Aq/FiniteTests.lean)
at each integral infinitesimal character. [Exactness of compact multiplicities](../../../lean/Upq/Aq/SpectralLength.lean)
therefore bounds the length of each admissible module with that character.
[Additivity](../../../lean/Upq/Aq/InductionExact.lean) gives the result for all
finite-dimensional coefficients. In entry 10(a) the hypothesis of
concentration reduces the sum to the given Harish–Chandra module.

**Lemma 5 (entry 10).** For a Harish–Chandra coefficient and a simple compact test $`F`$ the
multiplicity of $`F`$ in $`\mathcal E_{\mathfrak q}(Z)`$ equals

```math
\left\langle
F|_{K_L}\otimes\sum_i(-1)^i\bigwedge^i U_c^*,\
Z|_{K_L}\otimes\det U_n\otimes\mathrm{Sym} U_n
\right\rangle_{K_L},
```

where the bracket denotes the additive extension of the dimension of the
space of compact intertwiners from the first argument to the second.

**Proof.** A Harish–Chandra module is admissible and finitely generated, hence
has finite length by [Vogan, Corollary 5.4.16](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=159).
Use the last equality of [Vogan, Theorem 6.3.12](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190).
Replace alternating compact nilradical cohomology by its cochains.
This puts the dual exterior factor on the test and the noncompact
determinant on the coefficient. The signs agree since
$`(-1)^{S-j}=(-1)^{S+j}`$. Concentration gives the ordinary
multiplicity in degree $`S`$. $`\square`$

### Compact multiplicity pairing

**Entry 10(a).** Use the [compact root spaces and Euler class](admissions.md#v-generalized-blattner-formula).

Suppose $`\mathcal R_{\mathfrak q}^\bullet Z`$ is concentrated and
$`Y\simeq\mathcal R_{\mathfrak q}^{S}Z`$ is Harish–Chandra. The
[coefficient](../../../lean/Upq/Aq/CompactEuler.lean#L125) $`Z`$ is a determinant line,
possibly tensored with a Harish–Chandra module on one distinguished block.
Write $`U_n`$ as a [nonempty family of rectangles](../../../lean/Upq/Aq/CompactEuler.lean#L211)
$`A\otimes B^*`$, with $`A`$ and $`B`$ the earlier and later compact rows of
opposite signs in different blocks. Include every nonzero rectangle once.
Zero-dimensional rectangles are allowed. Each row outside the distinguished
block meets at most one rectangle.

For each simple compact type $`F`$ there is a [finite expansion](../../../lean/Upq/Aq/Blattner.lean#L160)
in irreducible compact Levi characters $`\chi_i`$ with integral coefficients $`c_i`$ such that

```math
\mathrm{ch}(F|_{K_L})\sum_j(-1)^j\mathrm{ch}(\bigwedge^j U_c^*)
  =\sum_i c_i\chi_i,\qquad
[Y:F]_K=\sum_i c_i m_i .
```

Here $`[Y:F]_K`$ denotes compact multiplicity. The [multiplicity](../../../lean/Upq/Aq/CompactEuler.lean#L287)
$`m_i`$ of $`\chi_i`$ in $`Z|_{K_L}\otimes\det U_n\otimes\mathrm{Sym}\,U_n`$
uses the dimensions of the joint highest weight spaces in each matrix
polynomial algebra. The two highest weights are summed independently.

**Justification.** Lemma 5 supplies the cochain pairing. Complete reducibility
and the compact Weyl character formula give the required
[character identities](../../../lean/Upq/Aq/Blattner.lean#L95) on the consecutive
rows of [each compact Levi](../../../lean/Upq/Aq/CompactEuler.lean#L78).
On $`A\otimes B^*`$ the second polynomial highest weight is dualized.
The determinant adds $`\dim B`$ on $`A`$ and $`-\dim A`$ on $`B`$.
At each scalar row at most one rectangle contributes a nonconstant weight.
At the distinguished block, move the finite-dimensional factors to the
test by tensor adjunction. This describes the sum for every ordering of the
rectangles, including zero-dimensional summands. The passage from Vogan's
identity to this precise expansion is external. Lean proves the
[Cauchy decomposition](../../../lean/Upq/Aq/RectangularCauchy.lean#L64),
[finite support](../../../lean/Upq/Aq/CompactEuler.lean#L351) and
[two-rectangle formula](../../../lean/Upq/Aq/CompactEuler.lean#L474).

### The compact formula

**Entry 10(b).** Apply Lemma 5 to a finite-dimensional $`Z`$. For a
compact test $`F`$, the dual of the first argument contributes
$`\mathrm{ch}(F^*)\prod_{\alpha\in\Phi(U_c)}(1-e^\alpha)`$, where
$`\Phi(U_c)`$ is the set of roots of the compact nilradical.
By [Weyl integration, Conrad–Landesman, Theorem 15.3](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=66),
the compact Levi contributes

```math
\frac{1}{|W_{K_L}|}
\prod_{\alpha\in\Delta_{K_L}^+}(1-e^\alpha)(1-e^{-\alpha}).
```

The disjoint union of $`\Phi(U_c)`$ and $`\Delta_{K_L}^+`$ is $`\Delta_K^+`$.
For each weight $`\beta`$ of $`U_n`$, the determinant times the symmetric
algebra contributes $`\sum_{k\ge1}e^{k\beta}`$. Grade every coordinate of
block $`i`$ by $`-i`$. All these weights have strictly positive grade, so
only finitely many terms contribute to the constant term for fixed
$`Z,F`$. This justifies the expansion term by term, as in
[Vogan, (6.3.13)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=191).
The full complex Levi character is invariant under permutations within
each block. Consequently the formula is independent of the assignment
of coordinates to the two compact rows with the prescribed block sizes.

The [external identity](../../../lean/Upq/Aq/BlattnerFormula.lean#L16)
is quantified over every centered Euler class, integral diagonal eigenbasis
and bijection of coordinates with the prescribed block labels. The upper
weight is weakly decreasing in the chosen order, and the lower weight is an
arbitrary multiset of cardinality $`q`$, read in decreasing order. In the
[coefficient](../../../lean/Upq/Aq/BlattnerCoefficient.lean#L16) the compact
Levi contributes the negative-root factors, the two full compact rows
contribute the positive-root factors, and the two compact characters are
dualized. For a pair in different blocks the
[noncompact exponent](../../../lean/Upq/Aq/EulerTrace.lean#L385)
is $`\pm(k+1)`$ for $`k\ge0`$, with the sign determined by the block order.
Coordinates in the same block contribute no such factor. This accounts
for both the determinant and the sign in the constant term. The external
identity includes this specialization of Weyl integration.

## Oscillator representations

[Entry 11](admissions.md#vi-theta-correspondence) concerns [each irreducible Hermitian source](../../../lean/Upq/Datum.lean#L11)
with its chosen invariant form. The quantifiers separate the measure, a globalization of this source,
and the polynomial realization at each target signature. The assertion about infinitesimal
characters concerns every simple quotient of the coinvariants at that same signature.

### Cartan integration

Let $`d=\min(p,q)`$ and $`h=|p-q|`$. In each of the $`d`$ mutually orthogonal hyperbolic
planes put $`a(t_i)=\left(\begin{smallmatrix}\cosh t_i&\sinh t_i\\\sinh t_i&\cosh t_i\end{smallmatrix}\right)`$,
and let $`a(t)`$ be their direct sum with the identity on the remaining directions.
The assumption is that the [image measure](../../../lean/Upq/CartanFormula.lean#L28)
under $`(t,k_1,k_2)\mapsto k_1a(t)k_2`$, with probability Haar measures on both copies of $`K`$
and the following [density](../../../lean/Upq/CartanJacobian.lean#L19) on all of $`\mathbb R^d`$, is left Haar.

```math
\prod_i |\sinh 2t_i|\,|\sinh t_i|^{2h}
\prod_{i<j}|\sinh(t_i-t_j)\sinh(t_i+t_j)|^2\,dt .
```

**Justification.** [Knapp, Theorem 7.39](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=477)
gives the decomposition and its regular fibers. Divide the two compact variables by
$`(k_1,k_2)\sim(k_1m,m^{-1}k_2)`$ for $`m\in Z_K(A)`$, where $`A=\{a(t)\}`$.
For a restricted root $`\alpha>0`$ and a basis vector $`E`$ of its real root space,
the two compact directions $`E+\theta E`$, one in each variable, give after left translation
the columns $`(e^{-\alpha(t)},e^{\alpha(t)})`$ and $`(1,1)`$ in the basis $`E,\theta E`$.
The absolute determinant is $`2|\sinh\alpha(t)|`$. The centralizer and radial directions
contribute a constant. The weights on the defining space are $`\pm t_i`$ and $`h`$ zeros.
Their ordered differences give multiplicities $`1,2h,2`$ for $`2t_i,t_i,t_i\pm t_j`$,
respectively. The singular image has measure zero by Sard's theorem. The change of
variables on the regular set, as in [Knapp, Proposition 8.19](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=547), gives the displayed density up to a positive scalar.
Integration over all chambers changes only that scalar, which Haar measure leaves free.
Lean proves [inversion and right invariance](../../../lean/Upq/CartanFormula.lean#L44).

### Globalization of the source

The [required action](../../../lean/Upq/OscillatorGlobalization.lean#L20) is on a locally convex
complex space $`E`$. It is continuous on each orbit. For each continuous seminorm $`p_0`$
there are a continuous seminorm $`q_0`$ and $`m\in\mathbb N`$ with

```math
p_0(\pi(g)v)\le (1+\mathrm{tr}(g^*g))^m q_0(v).
```

The injection $`X\hookrightarrow E`$ intertwines differentiation at zero on every
real one-parameter subgroup, after application of any continuous linear functional.
The original form extends to a jointly continuous invariant Hermitian form on $`E`$.

**Justification.** Take the smooth Fréchet globalization of moderate growth
[Bernstein–Krötz, §2.3.1, Lemma 2.10 and Theorem 10.6](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf#page=45).
Since $`g^{-1}=Jg^*J`$, the displayed height bounds the matrix norms of both
$`g`$ and $`g^{-1}`$. A fixed multiplicative constant is absorbed in $`q_0`$.
Differentiation follows from smoothness. The radical of the source form vanishes
by irreducibility and positivity on the chosen type. Admissibility identifies
$`\overline X`$ with the compact-finite contragredient $`X^\vee`$ via this form, type by type.
For a Banach globalization of $`X`$, its continuous contragredient globalizes $`X^\vee`$
by [Lemma 5.3](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf#page=24).
Take smooth vectors on both sides. The equivalence in section 10.4 identifies the second
space with the conjugate globalization. The continuous evaluation pairing then extends
the given form, and Hermitian symmetry follows by density.

### Oscillator hypotheses

Give source indices $`i`$ and target indices $`j`$ the signs of their respective rows.
On $`\mathcal P=\mathbb C[x_{ij}]`$ write $`\partial_{ij}=\partial/\partial x_{ij}`$ and put

```math
(C_{ij},B_{ij})=
\begin{cases}
(x_{ij},\partial_{ij})&\text{for equal signs},\\
(-\partial_{ij},x_{ij})&\text{for opposite signs}.
\end{cases}
```

The [two Lie actions](../../../lean/Upq/OscillatorQuotient.lean#L18) must commute on this
same space. The [compact operators](../../../lean/Upq/OscillatorPolynomial.lean#L23)
and [noncompact operators](../../../lean/Upq/OscillatorGeneration.lean#L24) together require

```math
E_{ik}^{G}=\sum_j C_{ij} B_{kj}+\delta_{ik}(s+a),\qquad
E_{jl}^{G'}=\sum_i C_{ij} B_{il}+\delta_{jl}q ,
\quad G'=U(r,s).
```

Each action must have a rational action of its complexified compact subgroup
compatible with the differential and the adjoint action. The target algebraic pair
is chosen as part of the realization.

**Calculation of the constants.** [Funke–Hofmann, (B.1)](https://arxiv.org/pdf/1903.00262v2#page=39)
gives the symmetric quadratic action. For their unitary generators see
[Lemmas B.1–B.2](https://arxiv.org/pdf/1903.00262v2#page=41).
These formulas use a choice of central character and a different basis. To
specify the conventions here, use the ordered operators above. The relations
$`[B_{ij},C_{kl}]=\delta_{ik}\delta_{jl}`$ give the commuting matrix actions.
Symmetric ordering adds $`(r+s)/2`$ and $`(p+q)/2`$ to the two diagonal operators
in the displayed order of multiplication. Twisting by
$`c=(a+b)/2`$ and $`c'=(q-p)/2`$ gives $`(r+s)/2+c=s+a`$ and $`(p+q)/2+c'=q`$.
For opposite signs, $`-\partial_{ij}x_{ij}=-x_{ij}\partial_{ij}-1`$. Thus the two
vacuum weights before twisting are $`\pm(r-s)/2`$ and $`\pm(p-q)/2`$ on the two rows,
as in [Paul, Lemma 2.5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=5).
The resulting integral weights give ordinary determinant twists of the natural
and contragredient polynomial actions on the compact rows. In noncompact directions
the equal-sign summands for the first index multiply by two variables and
the others differentiate twice with a minus sign. These formulas fix the
polarization and both signs. The existence of this simultaneous realization
in the stated algebraic coordinates is required in addition to the compact
weight calculation.

**Transfer to every simple quotient.** Form the [diagonal action](../../../lean/Upq/OscillatorDiagonal.lean#L54)
on $`\overline X\otimes\mathcal P`$ and divide by the span of its infinitesimal images.
Lean [identifies the kernel](../../../lean/Upq/OscillatorQuotient.lean#L54) by construction.
The [assumed transfer](../../../lean/Upq/OscillatorCharacter.lean#L44) is stated for
each real infinitesimal character $`\lambda`$ of the source after subtraction of
$`c\,\mathrm{tr}`$ from its Lie action. After subtraction of $`c'\,\mathrm{tr}`$ on
the target, the required character is $`(\lambda,\rho_{r+s-p-q})`$ up to permutation.

**Proof of the specialization.** Let $`Y`$ be such a simple quotient.
The nonzero quotient map gives a map
$`\mathcal P\to\mathrm{Hom}_{\mathbb C}(\overline X,Y)`$ by fixing the polynomial.
It intertwines the Lie actions by the defining relations. Compact equivariance
on the source follows by local finiteness and connectedness. For a fixed polynomial,
the associated map on $`\overline X`$ vanishes outside the finitely many compact
types dual to those generated by the polynomial. Admissibility makes their sum
finite-dimensional. Hence the image lies in $`(\overline X)^\vee\otimes Y=X\otimes Y`$.
The external tensor product is simple, so the map is onto. Undoing the two twists
on the covering groups therefore gives a corresponding pair in the sense of
[Paul, §1, p. 636](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=1).
Since $`p+q\le r+s`$, [Przebinda’s correspondence, Paul, Theorem 2.11, p. 642](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=7)
applies. The converse shift to the ordinary character is proved in
[the character calculation](../../../lean/Upq/OscillatorCharacter.lean#L54). $`\square`$

### Convergence for Hermitian sources

For the chosen globalization, [one exponent](../../../lean/Upq/OscillatorGlobalization.lean#L59)
$`m`$ bounds all matrix coefficients by a vector-dependent constant times the
$`m`$th power of the height. Lean proves the [pairing](../../../lean/Upq/OscillatorStage.lean#L60)
whenever $`r+s>2m+2(p+q-1)`$, and uses the same measure for all these ranks.
The form descends because it annihilates the infinitesimal relations. Equality
of its radical with that relation space is unnecessary.

The [orthogonal decomposition](../../../lean/Upq/HarmonicOrthogonality.lean),
[evaluation on highest weight spaces](../../../lean/Upq/OscillatorSpectrum.lean#L45),
[minimum-degree types in simple quotients](../../../lean/Upq/OscillatorMinimum.lean#L99)
and [factor from adding two opposite columns](../../../lean/Upq/OscillatorVacuum.lean#L61)
are deductions in Lean. In particular, compatibility across signatures is proved
from the fixed matrix actions. No choice of maps between different ranks occurs
in the axiom.
