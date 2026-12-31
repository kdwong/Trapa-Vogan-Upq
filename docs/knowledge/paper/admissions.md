# Assumptions and references

Each of the **22 project axioms** has one entry below, with a link to its
declaration, its full statement printed by Lean and its external references.
See the [dependence of the principal results](dependence.md#which-assumptions-are-used) for the hypotheses of each theorem.

**Reference** identifies the published result. **Specialization** explains its
application here. **Additional assumption** specifies what is required beyond
the cited statement. The [mathematical justifications](Justification.md)
use the same numbering as this catalogue.

The manuscript *First Signatures and Unitarity for U(p,q)*, dated
14 December 2026, supplies the numbering of the results being formalized.
**Manuscript location** records where the corresponding material occurs in
that text. It supplies no independent justification for an axiom.
See [Logical dependence of the principal results](dependence.md) for the
two directions of Theorem 1.3, the use of Theorem 18.1, and the scope of
the assumptions in §§3, 5, 22 and 23.

| Result | Project axioms used |
| --- | ---: |
| [Theorem 1.1](../../../lean/Upq/Main.lean) | 10 |
| [Theorem 1.3](../../../lean/Upq/Aq/Main.lean), each of its eight forms | 18 |
| [Corollary 1.4](../../../lean/Upq.lean) | 22 |

Theorems 1.1 and 1.3 have 6 axioms in common. The corollary uses their union.
The standard logical axioms `propext`, `Classical.choice`, and
`Quot.sound` are outside these counts. The [actual types printed by Lean](../../../lean/verification/axiom-statements.txt) include the implicit section variables.
The [Lean dependency report](../../../lean/verification/dependencies.txt)
and the [theorem dependencies](../../../lean/verification/theorems.tsv)
give the transitive dependencies.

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

[The algebraic construction and proofs of Lemmas 1–2](Justification.md#compact-representations-and-invariant-theory).

### 1. The algebraic pair for $`U(p,q)`$

For every pair of nonnegative integers $`p,q`$, there exists a
[`UnitaryPair p q`](../../../lean/Upq/Statement.lean#L23). For example, the proof of
[`exists_rank`](../../../lean/Upq/Realization.lean#L47) uses this assertion to choose a
pair in a larger rank. No maximality condition occurs in the definition.

**Lean declaration.** [`Upq.External.standardPair`](../../../lean/Upq/StandardPair.lean#L9). [Printed type](../../../lean/verification/axiom-statements.txt#L1).

**Reference.**
For the classical matrix group, the block diagonal subgroup
$`U(p)\times U(q)`$ is a maximal compact subgroup of $`U(p,q)`$.
[Kobayashi, §2.3, p. 22](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/18-Memoirs92.pdf#page=26)
states this identification for $`p,q\geq 1`$. See also
[Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Proposition 7.19(a), p. 448](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf#page=466)
for the general reductive group theorem. The [matrix proof](Justification.md#maximal-compact-subgroup)
also covers zero ranks.

For the compact types, see [Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=138),
Theorem 25.17 and [§27.3](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=147),
on the classification of simple modules of the semisimple factors and the passage
to general linear groups. [Wong–Zhang](https://arxiv.org/html/2401.15660v3), Theorem 2.3(a)–(b),
identifies $`\lambda_a`$-data with compact types.

**Additional assumption.** The [algebraic construction](Justification.md#algebraic-pair)
requires an ABPTV presentation, the Hopf
algebra of the compact complexification, block matrix coordinates and real involutions,
a continuous separating family of real points, and simple comodules with the prescribed
highest characters exhausting the compact types. The [FPP context](../../../lean/vendor/FPP/ClassicalFPP/ExternalUnitarySignatures.lean#L27)
also contains tangent representations and an assignment of representations to block data, irreducible and
Harish–Chandra for valid data. No bijection for this assignment is required. The compact
group supplying real points need not itself be identified with $`U(p)\times U(q)`$.

**Manuscript location.** §1, notation for the group and its compact types.

## Invariant theory

[The two quiver specializations following Lemma 2](Justification.md#compact-representations-and-invariant-theory).

### 2. Traces of oriented cycles

For matrices $`X,Y,Z`$ with two blocks of sizes $`p,q`$, let
$`F(X,Y,Z)=\mathrm{tr}(Y L(X)(Z))`$. The entries of $`L`$ are
homogeneous polynomials of degree $`n`$. Suppose the directional derivative of
$`F`$ is zero at every point for each simultaneous variation
$`(X,Y,Z)\mapsto([X,E],[Y,E],[Z,E])`$, where $`E`$ is any matrix unit in
either diagonal block. Then $`F`$ lies in the span of products of traces
of words in $`X,Y,Z,J`$, where $`J=\mathrm{diag}(I_p,-I_q)`$.
The axiom prescribes **no degrees** for these products.

**Lean declaration.** [`Upq.External.traceGenerators`](../../../lean/Upq/TraceTheorem.lean#L140). [Printed type](../../../lean/verification/axiom-statements.txt#L2).

**Reference.** [Craw–Yamagishi, Theorem 2.2(a), p. 5](https://arxiv.org/pdf/2312.08527#page=5)
with all vertices moving gives the Le Bruyn–Procesi theorem. In this application
there are four arrows for each matrix, one for each ordered pair of vertices.
There are no relations. Craw–Yamagishi, Theorem 1.1, also applies by taking the ideal of
relations to be zero.

**Specialization.** The derivative test for a polynomial suffices over $`\mathbb C`$. By linearity
it holds for every block diagonal matrix $`A`$. Along simultaneous conjugation
by $`\exp(-tA)`$ the derivative is therefore zero at every $`t`$. The two
general linear groups are connected and generated by exponentials. See [Etingof, §7, Theorem 7.5](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf) for the exponential map.
A trace around a cycle is a trace on the direct sum with the two projections
$`(I\pm J)/2`$ inserted. Expanding the projections and grouping successive
letters $`X,J`$ gives precisely a linear combination of the
[permitted products](../../../lean/Upq/TraceTheorem.lean#L23). Zero-dimensional vertices
may be deleted, since positive-length paths passing through them contribute
zero. The derivative-to-group implication and projection expansion remain
part of the external specialization.

**Proved in Lean.** [Simultaneous invariance](../../../lean/Upq/TraceTheorem.lean#L60)
follows from the differential equation for the four indices of $`L`$.
In the pairing $`\sum_{ij}Y_{ij}B_{ij}`$, the variation of $`Y`$ by
$`[Y,E_{ab}]`$ contributes
$`\sum_iY_{ia}B_{ib}-\sum_jY_{bj}B_{aj}`$. This cancels the two
contragredient terms, first for $`Z`$, then for $`Y`$.
[Projection onto one degree](../../../lean/Upq/GradedSpan.lean#L11) applied separately to
the three variables gives the [original component](../../../lean/Upq/TraceTheorem.lean#L146) of multidegree $`(n,1,1)`$.

### 3. Contractions of vectors and covectors

Write $`X=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)`$
with diagonal sizes $`p,n`$. Let $`f`$ be homogeneous of degree $`r`$, unchanged
when $`A`$ is replaced by zero, and annihilated at every point by the
infinitesimal conjugation action of every upper matrix unit. The assumed
generation statement puts $`f`$ in the span of products of entries of $`D`$
and $`CB`$, with no degree constraint on the products.

**Lean declaration.** [`Upq.External.contractionGenerators`](../../../lean/Upq/VectorCovectors.lean#L51). [Printed type](../../../lean/verification/axiom-statements.txt#L6).

**Reference.** [Craw–Yamagishi, Theorem 2.2(b), p. 5](https://arxiv.org/pdf/2312.08527#page=5),
for a moving vertex of dimension $`p`$ and a stationary vertex of dimension $`n`$.

**Specialization.** Restrict to $`A=0`$, a stable subspace. The derivative test
gives group invariance as in entry 2. There is no loop at the moving vertex
and hence no generator of type (a). Every path between stationary endpoints
is a concatenation of the loop $`D`$ and the excursion $`CB`$. Matrix
multiplication expresses its entries in the stated generators. In the
notation of [the contraction](../../../lean/Upq/VectorCovectors.lean#L19) the indices
$`i,j`$ give $`(CB)_{ji}=\sum_a B_{ai}C_{ja}`$. Pullback to all matrices
uses the deletion hypothesis. When $`p=0`$ only $`D`$ remains, and when
$`n=0`$ deletion makes $`f`$ constant. This interpretation of the quiver
theorem remains external.

**Proved in Lean.** [The generator degrees](../../../lean/Upq/VectorCovectors.lean#L24)
are one and two. The [homogeneous conclusion](../../../lean/Upq/VectorCovectors.lean#L58)
follows by [projection](../../../lean/Upq/GradedSpan.lean#L11) onto degree $`r`$ and
closure under addition and scalar multiplication, including the zero polynomial.

## Ordinary theta correspondence

[Proofs of the evaluation, convergence and added-column assertions](Justification.md#oscillator-representations).

### 4. Ordinary oscillator realizations and the integral on tensors

For each [datum](../../../lean/Upq/Datum.lean#L11) with $`p,q>0`$ and integers $`a,b`$,
one family of [realizations](../../../lean/Upq/Oscillator.lean#L19) is required for
**all** $`r,s\ge p+q`$ with $`r-s=a-b`$. At every such rank the assumption
includes the [orthogonal Schur decomposition](../../../lean/Upq/OscillatorResults.lean#L122),
[reciprocity on duals](../../../lean/Upq/SeeSaw.lean#L25), the
[two assertions on every simple quotient](../../../lean/Upq/Oscillator.lean#L51)
and [compatibility upon adding opposite columns](../../../lean/Upq/OscillatorResults.lean#L97).
Only the [tensor pairing](../../../lean/Upq/OscillatorResults.lean#L158) is restricted
to $`r+s\ge N`$, with one bound and one locally finite measure positive on
nonempty open sets.

**Lean declaration.** [`Upq.External.ordinaryFock`](../../../lean/Upq/OscillatorResults.lean#L192). [Printed type](../../../lean/verification/axiom-statements.txt#L12).

**Reference.**
[Folland](https://press.princeton.edu/books/ebook/9781400882427/harmonic-analysis-in-phase-space-pdf),
Chapter 4, for the metaplectic representation.
[Loke–Ma, §1 and Proposition 2.1, (7)–(9)](https://arxiv.org/pdf/1302.1031#page=7)
for the unique simple quotient and the full stable-range compact spectrum
of the lift of an irreducible genuine module.

[Paul](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/067CC33C0E6A7CA220B464E50B7A65AA/S0008414X0000729Xa.pdf/first-occurrence-for-the-dual-pairs-up-q-ur-s.pdf#page=4),
Theorem 2.2(2) (Howe) for minimal degree, Lemma 2.5 for the joint harmonics, and Theorem
2.11 (Przebinda) for infinitesimal characters.
[Sun–Zhu](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/3/12136/files/2022/08/ICM2022-Sun-and-Zhu.pdf#page=5),
Definition 2.2 and (2.1)–(2.2), for absolute convergence and the bilinear
pairing for a convergent genuine Casselman–Wallach representation. Their
(2.3) forms the quotient by the left kernel of that pairing.

The one-plane expansion is [Weedbrook et al., (40)–(41)](https://arxiv.org/pdf/1110.3234#page=8).
For an independent check of the constant coefficient see
[He, (1) and the Cartan determinant calculation on p. 11](https://www.math.lsu.edu/~hongyu/pub/fun_thetaf.pdf#page=11).

**Additional assumption.** The [normalizations](Justification.md#oscillator-representations) must hold
simultaneously, including conjugate-linear Schur isometries with reversed
arguments, bijectivity on duals for the particular restriction of $`\pi`$,
the [twists of the character](../../../lean/Upq/ThetaStage.lean#L18), and the two-column
vacuum recurrence. The algebraic surjection $`q:B\to T`$ in the pairing
has kernel spanned by infinitesimal relations. The invariant Hermitian form
annihilates these generators, and the integral gives its real part on the
chosen lifts. Its integrands are continuous at zero with prescribed value there.
This is a separate kernel assertion from Sun–Zhu (2.3). No equality of the
radical with $`\ker q`$ is assumed. Passage to these algebraic vectors and
a uniform convergence bound for a possibly nonunitary Hermitian source
remain external to Lean. [Lemmas 3–5](Justification.md#oscillator-representations)
give the deduction from the classical results, including a sufficient bound
on the total rank and the common choice of measure. The declaration specifies properties of the spaces, maps
and measure without identifying them by definition with a polynomial ring,
a tensor product or a particular Cartan density.

**Proved in Lean.** [Summing the orthogonal forms](../../../lean/Upq/OscillatorResults.lean#L129),
[descent of the tensor pairing](../../../lean/Upq/OscillatorResults.lean#L170),
[the vacuum factor](../../../lean/Upq/OscillatorResults.lean#L53),
[the common finite measure](../../../lean/Upq/OscillatorResults.lean#L14) and
[the simultaneous choice of ranks](../../../lean/Upq/OscillatorResults.lean#L204).
The limit and sign transfer are proved separately.

**Manuscript location.** §§3.1–3.5, including the pairing (19) and the vacuum calculation
(20). The signature conclusions of Proposition 3.1 are excluded from the assumption.

## Normalized real parabolic induction

[The proof for arbitrary flags and the closed chamber](Justification.md#the-ordinary-principal-series).

### 5. Existence of the normalized complete-flag module

For every $`p\ge n`$, integral angular weight $`\gamma`$, real exponent vector
$`\nu`$ and permutation $`\sigma`$, there exist a Harish–Chandra module, a
choice of paired axes and an evaluation functional satisfying the
[compact universal property](../../../lean/Upq/FlagCoordinates.lean#L40) and
[parabolic differential](../../../lean/Upq/NormalizedFlag.lean#L19).
No chamber condition is imposed.

**Lean declaration.** [`Upq.External.flag`](../../../lean/Upq/ParabolicParameters.lean#L40). [Printed type](../../../lean/verification/axiom-statements.txt#L24).

**Reference.** [Vogan, Definition 4.1.11, Proposition 4.1.12 and (4.1.13)–(4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80)
give normalized induction and compact restriction. Inversion changes right covariance
into left covariance. For $`i=\sigma(j)`$ with $`j`$ numbered from zero, the
$`x_i`$ and $`y_i`$ lines occupy opposite positions in the ordered flag.
The half-sum of the nilradical roots has coefficients
$`\pm(p+n-1-2j)/2`$ there. Adding the character differentials
$`\gamma_i/2\pm\nu_i`$ gives the two diagonal entries used in Lean.
[Wong–Zhang, §2.2, Method II](https://arxiv.org/pdf/2401.15660v3#page=7)
specifies the character $`J_1(\gamma_i,2\nu_i)`$.

**Additional assumption.** Existence with these coordinates for each
[unitary pair](../../../lean/Upq/Statement.lean#L23). Identifying *every*
[flag](../../../lean/Upq/NormalizedFlag.lean#L38) with the ordinary induced module is
a further step in entries 7–10. For fixed axes, evaluation represents the
same functor on finite-dimensional compact modules. One must assemble the
resulting isomorphisms on finite submodules, then use the parabolic differential
and compact equivariance to identify the full Lie actions. A change of axes
also requires conjugation. [Evaluation on lower types](../../../lean/Upq/CompactFrobenius.lean)
alone does not prove this uniqueness. The comparison of Lie actions requires
matching ordered parameters. See the [principal series conventions](Justification.md#the-ordinary-principal-series).

**Manuscript location.** §§5.1–5.2.

### 6. A nonzero support term for every occurring compact type

For each [datum](../../../lean/Upq/Datum.lean#L11) there is **one** valid block datum with
occurring base type. For each occurring $`\mu`$, there are arrays $`\omega,\nu`$
with $`\mu-\omega`$ a nonnegative integral sum of positive compact roots,
satisfying [circle restriction](../../../lean/Upq/Parabolic.lean#L45) and the
[Blattner condition](../../../lean/Upq/Parabolic.lean#L26). The latter requires
$`\nu+\rho_c`$ dominant on each residual row and a compact Weyl permutation
$`w`$ such that

$$
w(\nu+\rho_c)-(\lambda+\rho_n)
$$

is a nonnegative integral sum of positive noncompact roots. Here $`\lambda`$
lists the residual contents, $`\rho_c,\rho_n`$ are the compact and noncompact
half-sums, and the residual arrays are extended by zero off the unpaired positions.

**Lean declaration.** [`Upq.External.realParabolicSupport`](../../../lean/Upq/Parabolic.lean#L129). [Printed type](../../../lean/verification/axiom-statements.txt#L26).

**Reference.** [Wong–Zhang, Theorem 2.3, §2.1, Method II, steps (i)–(iii), and §2.2](https://arxiv.org/pdf/2401.15660v3#page=5)
give the inducing module and distinguished constituent. Removing *all* pairs
leaves the discrete series in step (iii). [Vogan, (4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=81)
gives a compact Levi constituent. A nonzero torus component of a highest vector
of that constituent gives $`\omega`$ by the highest weight theorem.
[Hecht–Schmid, Blattner’s formula](https://doi.org/10.1007/BF01404112)
for the remaining discrete series gives at least one nonzero partition number
since the alternating sum is nonzero.
See [Baldoni–Vergne, §2.2, equation (1)](https://webusers.imj-prg.fr/~michele.vergne/publications/discreteseries.pdf#page=13)
and [§4.1](https://webusers.imj-prg.fr/~michele.vergne/publications/discreteseries.pdf#page=40)
for the unitary group. Their two parameters are the discrete series
parameter $`\lambda`$ and the compact Harish–Chandra parameter
$`\nu+\rho_c`$. [The deduction](Justification.md#support-on-restriction)
also fixes the order of the noncompact roots.

**Additional assumption.** The simultaneous support assertion in these block
coordinates. Lean asks for a bijection of positions in each block giving
pair sums twice the content and remaining entry $`\nu_i`$. It imposes no row
condition on this bijection and asks only for the root inequality on
$`\omega`$, without requiring that $`\omega`$ itself occur.
[Transfer to the specified lowest type and the cut inequalities](../../../lean/Upq/Parabolic.lean#L143)
are proved in Lean.

**Manuscript location.** §2.3, first part of the proof of Lemma 2.2.

### 7. The irreducible tempered module at zero radial parameter

For every [ordered block datum](../../../lean/Upq/UpperTrapezoids.lean#L20) with zero residual
weight and dominant rows $`\tau=(B.\mathrm{top}\mid B.\mathrm{bottom})`$, every
flag with the given angular labels and zero radial parameters is irreducible
and has $`\tau`$ as a lowest compact type, in every order. The upper row need
not vanish.

**Lean declaration.** [`Upq.External.temperedBlocks`](../../../lean/Upq/ParabolicParameters.lean#L46). [Printed type](../../../lean/verification/axiom-statements.txt#L35).

**Reference.** [Wong–Zhang, Theorem 2.3 and §2.1, Methods I and II](https://arxiv.org/pdf/2401.15660v3#page=5).
The count $`2^r`$ for $`r`$ parallelograms is explained after Method I.
The parity conditions here give rectangles and upper trapezoids only.
Thus $`r=0`$, and Method II leaves a compact factor with trivial highest weight.

**Additional assumption.** Agreement of the two block constructions, including
the formula for $`\tau`$, and identification of each abstract flag with the
tempered induction. [Construction from the narrower bounds](../../../lean/Upq/LowerType.lean#L47)
used in the application is proved separately.

**Manuscript location.** §5.1 and the zero-parameter case in §5.4.

### 8. Continuous parameters for rectangles and upper trapezoids

For a [datum](../../../lean/Upq/Datum.lean#L11) with specified lowest type equal to the rows
in entry 7, there exist nonnegative $`\nu_i`$ and a shifted integral
infinitesimal character $`\Lambda`$ containing each $`\gamma_i/2\pm\nu_i`$.
[Parameters](../../../lean/Upq/ParabolicParameters.lean#L23) requires separate witnesses
for these entries. It does not prescribe their joint multiplicities.

For every $`w`$ preserving the [multiset](../../../lean/Upq/Translation.lean#L31) of
pairs $`(\gamma_i,\nu_i)`$ upon replacing $`\nu_i`$ by $`w_i`$, every
$`\sigma`$ with $`w\circ\sigma`$ weakly decreasing, and every corresponding
flag, each simple quotient **containing** the specified type is isomorphic
to the original module.

**Lean declaration.** [`Upq.External.upperParameters`](../../../lean/Upq/ParabolicParameters.lean#L56). [Printed type](../../../lean/verification/axiom-statements.txt#L43).

**Reference.** [Wong–Zhang, Definition 2.5, Method II and the final remark of §2.2](https://arxiv.org/pdf/2401.15660v3#page=6)
give the factor selected by the lowest type and the dominant ordering.
[Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32)
identifies the infinitesimal character with the differential of the parameter.
The [discussion on p. 34](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=34)
gives independence of the weakly dominant choice of parabolic for a standard
module.

**Additional assumption.** Recovering the indicated inducing data from this
particular lowest type, translating the character to the matrix convention,
and identifying the distinguished constituent for every permitted relabelling
and abstract flag. Existence of a quotient and survival of the type are
separate assertions.

**Manuscript location.** §5.1.

### 9. Survival of the lowest type in simple quotients

Assume the [ordered blocks](../../../lean/Upq/UpperTrapezoids.lean#L20) of entry 7 with
zero residual weight and prescribed rows $`\tau=(B.\mathrm{top}\mid B.\mathrm{bottom})`$.
For two flags with the same angular labels and order, suppose the first
has zero radial parameters, is irreducible and has lowest type $`\tau`$.
If the second has nonnegative radial parameters weakly decreasing in that
order, $`\tau`$ occurs in every simple quotient of the second.

**Lean declaration.** [`Upq.External.blockLowestInQuotient`](../../../lean/Upq/ParabolicParameters.lean#L66). [Printed type](../../../lean/verification/axiom-statements.txt#L46).

**Reference.** [Wong–Zhang, §2.1, Method II and the final remark of §2.2](https://arxiv.org/pdf/2401.15660v3#page=7)
identify lowest-type subquotients with quotients for the dominant choice
of parabolic. In the absence of parallelograms the tempered construction
has a single constituent. The compact spectrum is independent of the
radial parameters.
[Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32)
and [Proposition 6.6(1)–(4)](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=35)
give uniqueness and survival for an allowed Langlands parameter. Part (4)
presupposes admissibility of the continuous parameter. Irreducibility at
zero alone does not justify reversing that implication. The [discussion on p. 34](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=34)
allows one or two summands after a change of Cartan subgroup.
[Theorem 9.2](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51)
gives independence for weak parameters. [Lemma 7](Justification.md#quotients-on-chamber-walls)
groups equal positive exponents, includes all zero exponents in the residual
factor and uses [Sakellaridis, Theorem 10.5.2](https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=140)
on the coarser parabolic.
See also the [induction in stages on p. 63](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=63).

**Additional assumption.** Identification of the abstract block flags and
of the selected lowest type throughout the closed chamber, including
repeated and zero exponents. The assertion is restricted to these blocks.

**Manuscript location.** §§5.1 and 5.4.

### 10. The compact picture and regular rank-one integrals

Starting with any flag at the radii and order of an
[order datum](../../../lean/Upq/OppositionWord.lean#L17), the angular labels being
independent of that datum, one obtains a common compact picture with the
given evaluation. The [realizations](../../../lean/Upq/FlagIntertwiners.lean#L94)
range over **all** real exponents and orders. The
[opposite pairing and elementary intertwiners](../../../lean/Upq/FlagIntertwiners.lean#L113)
refer to this same picture.

**Lean declaration.** [`Upq.External.compactModel`](../../../lean/Upq/FlagIntertwiners.lean#L142). [Printed type](../../../lean/verification/axiom-statements.txt#L56).

**Reference.**
[Vogan, Definition 4.1.11, (4.1.13)–(4.1.15)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80)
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

**Additional assumption.** The [average](../../../lean/Upq/CompactIntegral.lean#L19)
uses a probability measure. For a last radius $`t\ge0`$, the
[cone action](../../../lean/Upq/InducedActions.lean#L34) has the prescribed scalar
on upper invariants and auxiliary [harmonic transitions](../../../lean/Upq/HarmonicTransition.lean#L25).
For every adjacent pair with difference $`t\ge0`$ either labelling of the
crossing is allowed. The [plane limit](../../../lean/Upq/FlagIntertwiners.lean#L65)
requires one sequence $`z_k>0`$ tending to $`t`$ and scalars $`c_k`$ common
to all string indices $`l`$, with
$`c_k I_l(z_k)\to u_l`$ for the [finite gamma sum](../../../lean/Upq/FlagIntertwiners.lean#L27)
$`I_l`$ and at least one $`u_l\ne0`$. The scalar must describe evaluation
on each represented string. These [coefficient identifications](Justification.md#intertwining-integrals)
are additional to meromorphic continuation. The axiom requires neither a
specified Laurent expansion nor a product of operators.
[Lemma 8](Justification.md#intertwining-integrals) computes the simultaneous
normalization $`c_k=z_k+d/2`$ with $`d=|\gamma_i-\gamma_j|`$ and
$`z_k=t+1/(k+1)`$. The subsequent cone calculation treats the last radius.

**Proved in Lean.** The [gamma recurrence and cancellation](../../../lean/Upq/FlagIntertwiners.lean#L42)
give the homogeneous beta identity at every positive regular parameter.
[Passage to the limit](../../../lean/Upq/FlagIntertwiners.lean#L70) gives the
identity at the specialization, without division by a potentially singular coefficient.

**Manuscript location.** §§5.3–5.5.

## Cohomological ranges and induction in stages

[The common normalization and the three range arguments](Justification.md#normalization-and-the-three-ranges).

### 11. Unitarity in the weakly fair range

For a $`\theta`$-stable parabolic with nilradical $`\mathfrak u`$, put
$`S=\dim(\mathfrak u\cap\mathfrak k)`$. A unitary determinant line in the weakly
fair range has unitarizable normalized right induction in degree $`S`$.

**Lean declaration.** [`Upq.Aq.External.weaklyFair`](../../../lean/Upq/Aq/WeaklyFair.lean#L126). [Printed type](../../../lean/verification/axiom-statements.txt#L59).

**Reference.** [Knapp–Vogan, Definition 0.52 and Theorem 0.53(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=33)
and [Theorem 0.54](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=34).
For differential $`\lambda`$, the Levi infinitesimal character is
$`\lambda+\rho_{\mathfrak l}`$. Its restriction to the Levi centre removes
$`\rho_{\mathfrak l}`$, so the test concerns $`\lambda+\rho(\mathfrak u)`$.
Theorem 0.54 gives positivity on the **left** middle degree. Theorem 0.53(b)
transports the conclusion to the right middle degree.

**Additional assumption.** The normalized right functor and the invariant positive
form in the stated algebraic conventions realize these objects. The [root sum](../../../lean/Upq/Aq/WeaklyFair.lean#L42),
[weakly fair inequality](../../../lean/Upq/Aq/WeaklyFair.lean#L61) and [application to a given
presentation](../../../lean/Upq/Aq/WeaklyFair.lean#L134) are proved. No nonvanishing is required.

**Manuscript location.** §21.2, convention for the right derived functor.

### 12. Cohomology of a character in the mediocre range

For determinant exponents $`\lambda_i`$ on blocks of sizes $`n_i`$ and the prescribed
signature, suppose that, for every $`i<j`$,

$$
\lambda_i-\lambda_j\geq-\max(n_i,n_j)-\sum_{i<k<j}n_k.
$$

The normalized right induction vanishes outside degree $`S`$. Every nonzero module
isomorphic to the middle degree is an irreducible Harish–Chandra module.

**Lean declaration.** [`Upq.Aq.External.trapa`](../../../lean/Upq/Aq/Transitivity.lean#L89). [Printed type](../../../lean/verification/axiom-statements.txt#L65).

**Reference.** [Trapa, Definition 3.4 and Lemma 3.5(c)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=6)
supply the hypothesis on the generalized Verma modules for all $`t\geq0`$ in
[Theorem 3.1(b)(i),(iv)](https://www.math.utah.edu/~ptrapa/newestaql.pdf#page=5).
Trapa uses left induction. For $`0\leq j\leq 2S`$ and the unitary line $`Z`$, Hermitian duality gives
$`(\mathcal L_j Z)^h\simeq\mathcal R^j(Z^h)`$ and $`Z^h\simeq Z`$.
See [Knapp–Vogan, Proposition 0.43(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=25)
and [Theorems 0.44(b) and 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26).
For $`j>2S`$ the relative cochains vanish since $`\dim(\mathfrak k/(\mathfrak k\cap\mathfrak l))=2S`$.
Finite length gives the Harish–Chandra property and permits dualizing the
irreducible-or-zero conclusion. No regularity as in Trapa's part (iii) is required.

**Additional assumption.** Application of this duality and finite-length argument
to FPP's determinant-twisted right induction. The equivalence of the displayed test
with [admissible ordering](../../../lean/Upq/Aq/Transitivity.lean#L66) is proved in Lean.

**Manuscript location.** §§21.2 and 22.1, including the range inequalities (114).

### 13. Concentration, irreducibility and unitarity in the good range

Let $`Z`$ be an irreducible Harish–Chandra coefficient for a $`\theta`$-stable
parabolic satisfying the strict [integral good-range condition](../../../lean/Upq/Aq/MiddleGood.lean#L25).
The normalized right induction vanishes outside degree $`S`$. Its middle degree is
nonzero, irreducible and Harish–Chandra, and is unitarizable whenever $`Z`$ is.

**Lean declaration.** [`Upq.Aq.External.good_range`](../../../lean/Upq/Aq/RangeTheorems.lean#L21). [Printed type](../../../lean/verification/axiom-statements.txt#L74).

**Reference.** [Knapp–Vogan, Definition 0.49, Theorems 0.50(a),(b),(c′) and 0.51(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31),
together with [Theorem 0.46(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26)
for finite length. Part (c′) uses strict positivity. Part (b) identifies the
right induction with the left induction to which Theorem 0.51 applies.

**Additional assumption.** The [central character test](../../../lean/Upq/Aq/MiddleGood.lean#L25)
uses a functional on the Levi enveloping algebra for the determinant-twisted
coefficient, with blocks in reverse order. The [determinant twist](../../../lean/Upq/Aq/RootGrading.lean#L74) adds $`2\rho(\mathfrak u)`$.
In reverse block order the ambient half-sum is $`\rho_{\mathfrak l}-\rho(\mathfrak u)`$.
Hence adding this half-sum to the twisted highest weight gives
$`\lambda_Z+\rho(\mathfrak u)`$, represented by $`f_i+(1-p-q)/2`$ in the
[chosen coordinates](../../../lean/Upq/Aq/ScalarTwist.lean#L22).
This interpretation and the application of the cited results to the specified
right functor are assumed. The [test for the enlargement](../../../lean/Upq/Aq/MiddleGood.lean)
is proved.

**Manuscript location.** §21.2, normalization.

### 14. Concentrated inner cohomology and induction in stages

Let $`P`$ refine a single block of $`Q`$ by the inner parabolic $`R`$.
For compatible determinant lines, suppose that the inner right induction is
concentrated in degree $`S_R`$, with middle module $`X`$. Induction for $`P`$
in degree $`S_P`$ is isomorphic to induction for $`Q`$ in degree $`S_Q`$ of
the product of $`X`$ with the unchanged characters.

**Lean declaration.** [`Upq.Aq.External.inductionInStages`](../../../lean/Upq/Aq/Transitivity.lean#L104). [Printed type](../../../lean/verification/axiom-statements.txt#L86).

**Reference.** [Vogan, *Representations of Real Reductive Lie Groups*, Proposition 6.3.6, pp. 351–353](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187).
Vogan's $`\mathfrak q^1,\mathfrak q^2,\mathfrak q^0`$ are respectively the
fine, coarse and inner parabolics, with unchanged factors included in the last.
The proof factors the top exterior powers as $`D^1=D^0\otimes D^2`$.
In the right induction spectral sequence only the row $`b=S_R`$ of
$`E_2^{a,b}=\mathcal R_Q^a(\mathcal R_{\mathrm{inner}}^b Z)`$ remains.
Hence total degree $`S_P=S_Q+S_R`$ has just the indicated term, with no
range condition on the outer induction.

**Additional assumption.** Application of the spectral sequence to the
[specified refinement](../../../lean/Upq/Aq/Transitivity.lean#L20), including the identification
of its inner middle degree with the [prescribed product](../../../lean/Upq/Aq/Extension.lean#L38).
The [compatibility of the roots, characters, twists and degrees](../../../lean/Upq/Aq/Transitivity.lean#L46)
is proved separately.

**Manuscript location.** §22.1, last paragraph.

## Langlands parameters and block recovery

[Definitions of the two multisets and proofs of the identification and restoration assertions](Justification.md#the-block-labels).

### 15. Block data for a simple module of real infinitesimal character

For every irreducible Harish–Chandra module $`X`$ of real infinitesimal character
there exists a valid ordered block datum with the prescribed lowest type on $`X`$,
the signed coordinates of an infinitesimal character of $`X`$ up to permutation,
and a realization of $`X`$ as a subquotient of the induced principal series.

**Lean declaration.** [`Upq.Aq.External.classification`](../../../lean/Upq/Aq/BlockWitness.lean#L76). [Printed type](../../../lean/verification/axiom-statements.txt#L99).

**Reference.** [Wong–Zhang, Definitions 2.1–2.2, Theorem 2.3 and Example 2.4](https://arxiv.org/pdf/2401.15660v3#page=3)
give the compact correspondence and the lowest-type convention. Theorem 2.3
concerns tempered modules. The general existence assertion is in
[§2.2, Definition 2.5, Method I and the paragraph before Example 2.6](https://arxiv.org/pdf/2401.15660v3#page=6).
A block of content $`c`$ contributes $`c+t,c-t`$ for each nonnegative
exponent $`t`$ and one further $`c`$ for an unmatched position. In Method I
the Levi content is shifted by $`-\rho(\mathfrak u)`$, cancelled by induction
([Knapp–Vogan, Proposition 0.48](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31)).

**Additional assumption.** All three identifications hold simultaneously for
FPP's [principal series and normalized right induction](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L235)
and the matrix infinitesimal character. The passage to [unordered valid
labels](../../../lean/Upq/Aq/BlockWitness.lean#L51) and [comparison with a prescribed
integral spectrum](../../../lean/Upq/Aq/BlockWitness.lean#L84) are proved. No inducing
determinant line is asserted.

**Manuscript location.** §21.4, the recalled parametrization at the beginning of the proof
of Lemma 21.4.

### 16. Real induction from the block parameters

Suppose $`p=q+h`$, there are no parallelograms, every lower position is paired
and the unmatched upper contents give $`\rho_h`$ for $`U(h)`$. The designated
simple module occurs as a subquotient of every specified normalized flag
induction with the prescribed angular and radial orders.

**Lean declaration.** [`Upq.Aq.External.methodII`](../../../lean/Upq/Aq/LargeFlag.lean#L21). [Printed type](../../../lean/verification/axiom-statements.txt#L108).

**Reference.** [Wong–Zhang, §2.1, Method II, steps (i) and (iii)](https://arxiv.org/pdf/2401.15660v3#page=5)
and [§2.2, Method II and the paragraph before Example 2.6](https://arxiv.org/pdf/2401.15660v3#page=7).
For each [pair](../../../lean/Upq/Aq/Saturation.lean#L25) $`(2c,t)`$ the character is
$`J_1(2c;2t):z\mapsto(z/|z|)^{2c}|z|^{2t}`$. The remaining compact highest
weight is $`\rho_h-\rho_h=0`$. Equation (5) illustrates the different
tempered procedure (ii′) for a parallelogram.

**Additional assumption.** Identification of the Method I constituent specified
by [the labels](../../../lean/Upq/Aq/Parameters.lean#L27) with the lowest-type constituent
of Method II in the [flag realization](../../../lean/Upq/NormalizedFlag.lean#L38), including
all allowed orders of equal exponents. The [constraints on unpaired entries](../../../lean/Upq/Aq/Saturation.lean)
and the [passage from a subquotient to a quotient](../../../lean/Upq/Aq/LargeFlag.lean#L47)
are proved separately.

**Manuscript location.** §21.4, real induction in the proof of Lemma 21.4.

### 17. Equality of the designated real Langlands parameters

For each strictly positive exponent $`t`$ in a block of content $`c`$, record
$`(2c,t)`$ and delete one position in each row. Omit empty blocks and keep the
shapes and contents of the remaining blocks, with all exponents zero.
Two labelled simple Harish–Chandra modules are isomorphic if and only if both
the multisets of recorded pairs and the multisets of remaining blocks agree.

**Lean declaration.** [`Upq.Aq.External.langlands`](../../../lean/Upq/Aq/RestoreLabels.lean#L67). [Printed type](../../../lean/verification/axiom-statements.txt#L123).

**Reference.** [Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32)
classifies by conjugacy classes of Langlands triples. See also Proposition 6.6
for the continuous parameter. [Wong–Zhang, Theorem 2.3](https://arxiv.org/pdf/2401.15660v3#page=3)
distinguishes the residual tempered modules by their compact data, and
[§§2.1–2.2, Method II](https://arxiv.org/pdf/2401.15660v3#page=6) describe
the complex characters and the choice between tempered constituents.
The precise rule for changing orientations is given by
[Wong, end of Example 4.9, p. 14, before Definition 4.10](https://arxiv.org/pdf/2210.08684#page=14).
The [reconstruction in Lemma 10](Justification.md#orientation-and-the-two-multisets) proves
that the two multisets remember exactly the data modulo those changes.

**Additional assumption.** The exact correspondence between the stated
[two multisets](../../../lean/Upq/Aq/RestoreLabels.lean#L21) and equivalence classes of
Langlands parameters remains an input to Lean in both directions. In particular, a
parallelogram with no remaining positions loses its orientation, whereas
one with a zero exponent retains it. Theorem 6.1 alone does not give this rule.
[Validity of each remaining block](../../../lean/Upq/Aq/RestoreLabels.lean#L45) and
[cancellation of common factors](../../../lean/Upq/Aq/RestoreLabels.lean#L57) are proved.

### 18. Induction from three separated consecutive parts of a block datum

Put $`N=p+q>0`$ and let $`m>0`$. Suppose the middle labels have [integral
coordinates](../../../lean/Upq/Aq/Parameters.lean#L33) $`L`$, with $`M>0`$ and
$`-M<x<M+N-1`$ for every $`x\in L`$. On the two exterior $`U(m)`$ factors
take $`\det^M`$ and $`\det^{-M}`$. Assume that the restored data are valid
and strictly ordered between parts, and that the [normalized middle-degree
induction](../../../lean/Upq/Aq/Extension.lean#L70) is irreducible. It has a simple
Harish–Chandra subquotient with the restored labels.

**Lean declaration.** [`Upq.Aq.External.separatedPartition`](../../../lean/Upq/Aq/Recovery.lean#L25). [Printed type](../../../lean/verification/axiom-statements.txt#L130).

**Reference.** [Salamanca-Riba–Vogan, (2.3a)–(2.3h)](https://math.mit.edu/~dav/unitAMrev.pdf#page=17)
and [Theorem 2.13(a)–(b)](https://math.mit.edu/~dav/unitAMrev.pdf#page=18)
identify the shifted compact parameter and a distinguished irreducible subquotient
of **left** induction. On three parts of sizes $`m,N,m`$, the doubled contents
are restored by adding $`N+m,0,-(N+m)`$, respectively. See the
[calculation](dependence.md#the-shift-in-entry-18) for the distinction from the
shift printed after [Wong–Zhang, §2.3, (7)](https://arxiv.org/pdf/2401.15660v3#page=8).
The coordinate gaps give the strict good range. [Knapp–Vogan, Theorem 0.50(a),(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31)
gives concentration and the middle-degree isomorphism. Apply
[Vogan, Proposition 6.3.6](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187)
with a single surviving outer degree for the subquotient condition, and
[Salamanca-Riba–Vogan, Proposition 2.8 and Theorems 2.9 and 2.13](https://math.mit.edu/~dav/unitAMrev.pdf#page=15)
for the lowest type. [Lemma 11](Justification.md#restoring-the-three-parts) gives the argument.

**Additional assumption.** In this separated irreducible case the designated
subquotient occurs in the normalized **right** induction with the full restored
labels, including the continuous parameters and the residual orientations.
A lowest type and an infinitesimal character alone do not establish this
identification. The [separation and restoration](../../../lean/Upq/Aq/RestoreLabels.lean#L157)
and [passage from subquotient to isomorphism](../../../lean/Upq/Aq/Recovery.lean#L37)
are proved in Lean.

## Euler classes and tensor identities

[The simultaneous choice of character formulas](Justification.md#euler-classes-and-finite-characters).

### 19. Compact Euler multiplicity for a finite family of mixed rectangles

Let $`S=\dim(\mathfrak u\cap\mathfrak k)`$ for the given ordered parabolic.
Suppose that normalized right induction is concentrated in degree $`S`$,
and that its value in that degree is isomorphic to the indicated
Harish–Chandra module. The [inducing coefficient](../../../lean/Upq/Aq/CompactEuler.lean#L144)
is either a character or a determinant character times a Harish–Chandra
module on **one** block. In the latter case the
[product](../../../lean/Upq/Aq/Extension.lean#L38) includes the determinant on the
distinguished block as well. No irreducibility hypothesis is imposed on
that factor.

For any finite, nonempty list without repetition enumerating the mixed
rectangles, every nonzero rectangle must occur. Zero-dimensional rectangles
are allowed. Each upper or lower row outside the distinguished block may
meet at most one rectangle. For each dominant compact test, the asserted
[Euler pairing](../../../lean/Upq/Aq/Blattner.lean#L160) is an **existence** assertion
for the ambient character, its signed restriction after multiplication by the
compact exterior factor, and the resulting equality of multiplicities.

**Lean declaration.** [`Upq.Aq.External.blattnerCauchy`](../../../lean/Upq/Aq/CompactEuler.lean#L437). [Printed type](../../../lean/verification/axiom-statements.txt#L150).

**Reference.** [Vogan, *Representations of Real Reductive Lie Groups*, Theorem 6.3.12, pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190).
The final equality of that theorem applies to a finite-length inducing
module. Its preceding upper bound alone would be insufficient.
For the finite compact test, replace the alternating cohomology of
$`\mathfrak u\cap\mathfrak k`$ by the alternating cochains. This multiplies
the restricted test by $`\sum_j(-1)^j\bigwedge^j(\mathfrak u\cap\mathfrak k)^*`$.
On the other side, the determinant and symmetric algebra concern
$`\mathfrak u\cap\mathfrak p`$. The equality
$`(-1)^{S-j}=(-1)^{S+j}`$ gives a positive sign in the concentrated degree.
[Macdonald, Chapter I, §4, (4.3)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf)
applied to the two alphabets of each matrix space, with the second alphabet
inverted, gives the multiplicity-one Schur factors. Which alphabet is inverted
depends on the order of the two blocks. Moving a factor to the test takes
its dual. [Wong–Zhang, (24)](https://arxiv.org/html/2401.15660v3) concerns an
inducing character and does not cover the arbitrary distinguished factor.

**Additional assumption.** The generalized Blattner and Cauchy formulas must
give the indicated finite character test in the normalization of FPP's right
induction, with the compact multiplicities of the Harish–Chandra factor.
The passage from the abstract Euler identity to this particular expansion
remains an input. Concentration is an explicit hypothesis.

**Proved in Lean.** Every rectangle has at least one endpoint outside the
distinguished block. Its row determines the partition or its reversed
negative, including zero padding. Consequently the
[family of partitions is unique if it exists](../../../lean/Upq/Aq/CompactEuler.lean#L305).
The [support is finite](../../../lean/Upq/Aq/CompactEuler.lean#L340), and the
[ordinary finite sum](../../../lean/Upq/Aq/CompactEuler.lean#L354) in the assumption
[equals the sum over all labels](../../../lean/Upq/Aq/CompactEuler.lean#L359).
Thus the convention that Lean assigns zero to a sum of infinite support
is never used to obtain a multiplicity. [Counting the mixed roots](../../../lean/Upq/Aq/CompactEuler.lean#L238)
gives the two determinant shifts. [Tensor contraction](../../../lean/Upq/Aq/CompactEuler.lean#L199)
gives the double multiplicity sum, including zero for invalid labels.
[Specialization to two factors](../../../lean/Upq/Aq/CompactEuler.lean#L404)
reduces the product of scalar multiplicities to the simultaneous matching
condition and proves [the original compact Euler assertion](../../../lean/Upq/Aq/CompactEuler.lean#L450).

**Manuscript location.** §22.3, preceding (115), and the compact calculation in §30.

### 20. The Euler operation on the inducing side

Write $`S=\dim(\mathfrak u\cap\mathfrak k)`$ for the compact degree.
The centered Euler class uses signs $`(-1)^{j+S}`$ in cohomological degree
$`j`$. A finite Levi character is represented by its alternating Weyl numerator.

**Lean declaration.** [`Upq.Aq.Pf.External.cohomologicalEuler`](../../../lean/Upq/Aq/LeviTensor.lean#L478). [Printed type](../../../lean/verification/axiom-statements.txt#L168).

**Reference.** [Vogan, Definition 7.2.8 and Lemma 7.2.9(a)–(b), pp. 444–445](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=234)
give the **unprojected** tensor identity on the Grothendieck group. Multiplication
of both sides by the sign of the compact degree centers the identity.
For the proof on the inducing side see [Lemma 6.1.22 and (6.1.23), p. 313](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=168)
for exactness and adjunction of coinduction, [Lemma 6.2.12, pp. 332–333](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=178)
for the long exact sequence, and [Lemmas 7.2.2(b)–(c) and 7.2.3(b), pp. 437–440](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=230)
for tensoring through coinduction and derived Zuckerman functors and
the spectral sequence **given** a filtration of the restricted coefficient.
To obtain that filtration, let the grading element act by $`-i`$ on
block $`i`$. The sums of weight spaces of grade at least $`a`$ form a
finite filtration as $`a`$ varies. The Levi preserves the grades, and
the radical strictly raises them, hence acts trivially on the quotients.
Tensor with the determinant-twisted coefficient and apply exact coinduction.
[Knapp–Vogan, Theorem 0.46(a)–(b)](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=26)
gives finite length and the equality of the left and right Euler classes.
[Proposition 0.48](https://www.math.stonybrook.edu/~aknapp/books/brown/KV-Intro.pdf#page=31)
gives the infinitesimal character. For general homological statements see
[Stacks, Lemma 13.20.4(1)](https://stacks.math.columbia.edu/tag/0156)
and [Etingof–Gelaki–Nikshych–Ostrik, Theorem 1.5.4](https://pages.uoregon.edu/vostrik/book/surv-205.pdf#page=22).
For the exterior character see
[Macdonald, Chapter I, §5, (5.17)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=84).

**Specialization.** The [tensor functor](../../../lean/Upq/Aq/LeviTensor.lean#L204)
uses $`W^*`$ for an arbitrary finite-dimensional ambient coefficient $`W`$.
Thus the finite character on the right is that of the restricted **dual**.
For the exterior power with the positive sign, take $`W`$ dual to that
power. With the negative sign interchange the two choices.
For an exact sequence $`0\to Y\to X\to Z\to0`$, let $`B_j,A_j,C_j`$
denote the classes after the $`j`$th derived functor, respectively, and
let $`D_j`$ be the class of the incoming connecting image in degree $`j`$
of $`Y`$. Exactness gives

$$
 B_j+C_j=A_j+D_j+D_{j+1}.
$$

If the cohomologies of $`X,Z`$ vanish above $`n`$, that of $`Y`$ vanishes
above $`n+1`$ and $`D_0=D_{n+2}=0`$. This is the bounded relation used by
Lean. The relation alone does not specify actual connecting morphisms.

The source acts on the Grothendieck group. The [map in Lean](../../../lean/Upq/Aq/LeviTensor.lean#L394)
is additive on the full integral group algebra of weights. To extend an
operation on the alternating numerators, take the sum of the coefficients
of strictly dominant monomials times the assigned classes. Within each
regular orbit there is exactly one such monomial, with coefficient one in
its dominant numerator. Singular alternants vanish. This explains why the
extension needs no division by a Weyl group order.

**Additional assumption.** The [Euler operation](../../../lean/Upq/Aq/LeviTensor.lean#L384)
has the specified values at lines and infinitesimal characters at regular weights.
The [finite-dimensional data](../../../lean/Upq/Aq/LeviTensor.lean#L352)
include the realization of the Levi numerators, the exterior action on composition
series, the [long exact sequence on multiplicities](../../../lean/Upq/Aq/LeviTensor.lean#L272)
and a [finite filtration](../../../lean/Upq/Aq/LeviTensor.lean#L256)
of the normalized coinduced module tensored with the restricted coefficient.
Its quotients are normalized coinductions and their Levi numerators sum to
the product of finite characters. This last assertion precedes all derived
functors. The functions $`C,D`$ are constrained by these identities. They
are not independently defined character maps. In particular, the field
`irreducible` only asks for a finite-dimensional coefficient realizing each
regular numerator. Simultaneous realization of these data, for every block
ordering and for the chosen FPP functors, is an input beyond Lemma 7.2.9.

**Proved in Lean.** [Projection in every degree](../../../lean/Upq/Aq/LeviTensor.lean#L229)
uses FPP's [derived Zuckerman isomorphism](../../../lean/vendor/FPP/ClassicalFPP/ZuckermanTensorProjection.lean#L93).
[Cancellation of the connecting images](../../../lean/Upq/Aq/LeviTensor.lean#L286)
gives [additivity along the filtration](../../../lean/Upq/Aq/LeviTensor.lean#L326)
and hence [the tensor identity on numerators](../../../lean/Upq/Aq/LeviTensor.lean#L372).
[Exterior multiplication](../../../lean/Upq/Aq/LeviTensor.lean#L43) and
[cancellation of singular numerators](../../../lean/Upq/Aq/LeviTensor.lean#L70)
give the [unprojected expansion](../../../lean/Upq/Aq/LeviTensor.lean#L424)
for both signs. The [former Euler family](../../../lean/Upq/Aq/LeviTensor.lean#L480)
is constructed from these results.

**Manuscript location.** §§22.2–22.3. See the [tensor
argument](dependence.md#the-two-induction-formulas).

### 21. Compact Euler characters

**Lean declaration.** [`Upq.Aq.Pf.External.compactCharacter`](../../../lean/Upq/Aq/CompactTests.lean#L118). [Printed type](../../../lean/verification/axiom-statements.txt#L170).

**Reference.** [Vogan, Theorem 6.3.12 and the grading element in (6.3.13), pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190),
[Etingof, Theorem 26.4](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=141)
and [Conrad–Landesman, Theorem 15.3](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf#page=66)
give the generalized Blattner, Weyl character and Weyl integration formulas.

**Specialization.** For block $`i`$ give every coordinate grading $`-i`$.
A mixed root from a later block $`j`$ to an earlier block $`i`$ has grade
$`j-i\geq 1`$. Fix the compact test. All factors other than the mixed
geometric series have finite weight support. If $`M`$ is the maximum
absolute grade of this finite support, with zero included, a term
contributing to weight zero can have no mixed exponent greater than $`M`$.
This gives the **individual** cutoff for each root, as opposed to a
cutoff by total symmetric degree. The [exponent](../../../lean/Upq/Aq/EulerTrace.lean#L403)
starts at one because of the determinant. Equal block indices contribute
only exponent zero. For each finite cutoff, linearity on finite Laurent
polynomials shows that **every** [extractor](../../../lean/Upq/Aq/EulerTrace.lean#L588)
taking the prescribed values on monomials agrees with the constant term.
No continuity of this functional is needed.

**Additional assumption.** For a fixed compact test the [finite constant
term](../../../lean/Upq/Aq/EulerTrace.lean#L614) stabilizes at the centered
Euler multiplicity times the order of the compact Levi Weyl group.
Each root line contributes the terms of degrees $`1,\ldots,n`$ of its
determinant times its symmetric algebra. The [assumed formula](../../../lean/Upq/Aq/EulerTrace.lean#L642)
uses finite Weyl numerators and the linear functional that picks out weight
zero. It includes the identification of this stabilized coefficient with
the stated FPP class. More precisely, it requires the
[dual compact Weyl identity](../../../lean/Upq/Aq/EulerTrace.lean#L131) for every
decreasing upper weight and a choice of [Levi character](../../../lean/Upq/Aq/WeylRefinement.lean#L51)
for each regular arrangement, independent of the test and extractor.
The factor is $`\prod_i r_i!\,s_i!`$ for block sizes $`(r_i,s_i)`$,
the [compact Levi order](../../../lean/Upq/Aq/CompactFormula.lean#L47).
The right side refers to the **same** operation chosen in entry 20.
A formula for a different choice of Euler classes would be insufficient.

**Proved in Lean.** [Finite upper coefficient extraction](../../../lean/Upq/Aq/EulerTrace.lean#L426)
and [lower torus orthogonality](../../../lean/Upq/Aq/EulerTrace.lean#L591)
give the [finite integral](../../../lean/Upq/Aq/EulerTrace.lean#L620).
[Uniform decay of each geometric tail](../../../lean/Upq/Aq/EulerTrace.lean#L360)
justifies [passage to the limit under the integrals](../../../lean/Upq/Aq/EulerTrace.lean#L574).
[Summation on the chosen circles](../../../lean/Upq/Aq/EulerTrace.lean#L631)
gives the [compact trace](../../../lean/Upq/Aq/EulerTrace.lean#L659).

### 22. Normalized real induction

**Lean declaration.** [`Upq.Aq.Pf.External.principalCharacter`](../../../lean/Upq/Aq/CompactTests.lean#L123). [Printed type](../../../lean/verification/axiom-statements.txt#L172).

**Reference.** [Vogan, Lemma 4.5.2(a)–(b), pp. 206–207](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=112)
gives the tensor identity for normalized real induction and a filtration
with the induced successive quotients. [Definition 4.1.11 and (4.1.13)–(4.1.15), pp. 142–145](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=80)
give the normalization and compact reciprocity.
[Lemma 4.1.16, p. 146](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=82) gives the infinitesimal character.
See [Etingof, Theorem 35.6](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=191)
for Peter–Weyl. [Vogan, Lemma 3.2, especially (2)](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-exposition-of-salamanca-vogan.pdf#page=8)
gives finite length and the infinitesimal character for normalized
induction from an irreducible admissible representation.
See [Vogan, Corollary 7.2.10, pp. 445–446](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=234)
for the associated coherent families. Lemma 4.5.2 applies before passing to
coherent families and is sufficient for the real tensor identity.

**Additional assumption.** The [normalized principal operation](../../../lean/Upq/Aq/RealEuler.lean#L47)
is required for **every** [exterior operation](../../../lean/Upq/Aq/ExteriorTensor.lean#L80).
For $`p=q+h`$ and every order of the paired axes, write $`x_i^+,x_i^-`$
for their two integer labels and $`x_j^0`$ for a residual label, indexed from
zero. The [normalization](../../../lean/Upq/Aq/PrincipalTensor.lean#L41) is

$$
 \gamma_i=x_i^++x_i^-+1-p-q,\qquad
 \nu_i=(x_i^+-x_i^-)/2,\qquad
 \lambda_j=x_j^0-(p-1-j).
$$

For decreasing residual $`\lambda`$ the axiom gives the unprojected tensor
identity for the positive exterior powers on residual Weyl numerators, the
infinitesimal-character support and the implication from nonzero compact
multiplicity to a nonzero covariant map. The last assertion is only one
direction of reciprocity. Actual composition factors are required for
**every abstract flag** when $`\lambda=0`$. No sign or ordering of the
radial parameters is required here. As in entry 5, the abstract flag
identification remains external.

The extension from alternating numerators is as in entry 20, now permuting
only the residual slots. The [exterior realization](../../../lean/Upq/Aq/ExteriorTensor.lean#L72)
specifies the Lie action. Comparing two such realizations yields a Lie
intertwiner, which is an intertwiner for the algebraic pair by
[connectedness](../../../lean/Upq/Connected.lean#L58). Independence of the composition
series then uses Jordan–Hölder. The lemma on ordinary induced modules alone
does not supply all these compatibilities.

**Proved in Lean.** The [residual wall calculation](../../../lean/Upq/Aq/RealEuler.lean#L72)
and [exterior expansion](../../../lean/Upq/Aq/RealEuler.lean#L89) give the unprojected real tensor rule. [The joint assertion](../../../lean/Upq/Aq/CompactTests.lean#L126)
follows by using the exterior operation of entry 20.

**Manuscript location.** §§22.2–22.3 and §23.2, before the evaluation of the multiplicities
in Lemma 23.3.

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
