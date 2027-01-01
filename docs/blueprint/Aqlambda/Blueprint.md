# Weakly fair $`A_{\mathfrak q}(\lambda)`$ for $`U(p,q)`$

**Theorem 1.3 and Corollary 1.4.** This account follows the formal proof of the results on p. 3 of the manuscript dated 14 December 2026. The proof admits singular infinitesimal characters. Only the corollary uses the first signature criterion as an equivalence.

The graph records the mathematical dependencies of the assertions stated here. Select a vertex to highlight its prerequisites. The external results are listed separately. The other assertions have Lean proofs relative to those inputs. A reference to a section identifies its role in the proof and need not mean that every result in that section was formalized.

## A · Algebraic modules and character presentations
<!-- 3, 82, 87 |  | definitions -->

Let $`N=p+q`$, $`K=U(p)\times U(q)`$ and $`\rho_n=((n+1-2i)/2)_{i=1}^n`$. Put $`\mathfrak g=\mathfrak{gl}_N(\mathbb C)`$ and $`K_{\mathbb C}=\mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)`$, acting by block diagonal conjugation on $`\mathfrak g`$.

**Definition.** Let $`\iota:\mathfrak k=\mathrm{Lie}(K_{\mathbb C})\hookrightarrow\mathfrak g`$ be the block diagonal inclusion. A $`(\mathfrak g,K)`$-module in the sense of ABPTV is a complex vector space $`X`$ with a rational action $`\pi`$ of $`K_{\mathbb C}`$ and a complex Lie algebra action $`\sigma`$ of $`\mathfrak g`$ satisfying

```math
d\pi(D)=\sigma(\iota D),\qquad
 \pi(k)\sigma(Y)=\sigma(\mathrm{Ad}(k)Y)\pi(k)
```

for all $`D\in\mathfrak k`$, $`k\in K_{\mathbb C}`$ and $`Y\in\mathfrak g`$. A morphism intertwines both actions. The module is irreducible if it is nonzero and has no nonzero proper subspace stable under both actions. It is a Harish–Chandra module if it is finitely generated over $`U(\mathfrak g)`$ and $`\dim_{\mathbb C}\mathrm{Hom}_{K_{\mathbb C}}(V,X)<\infty`$ for every irreducible rational $`K_{\mathbb C}`$-module $`V`$.

The infinitesimal character is specified by the action of the center on a Verma module of highest weight $`\Lambda-\rho_N`$. We require $`\Lambda\in\rho_N+\mathbb Z^N`$ up to permutation. Record the multiset $`L`$ of integral labels $`\Lambda_j+(N-1)/2`$, counting every repetition.

A column $`i`$ consists of a signature $`(r_i,s_i)`$ of size $`n_i=r_i+s_i>0`$ and an integer interval $`[l_i,l_i+n_i-1]`$. For an ordered list $`J`$ of signature $`(p,q)`$ put

```math
e_i=l_i-\sum_{j\gt i} n_j,\qquad
g_i=e_i+\tfrac12\left(\sum_{j\gt i}n_j-\sum_{j\lt i}n_j\right).
```

The corresponding string is $`g_i+\rho_{n_i}`$. Its integral labels are exactly the entries of column $`i`$.

A **presentation** of $`X`$ requires $`X\ne0`$, such a list with $`g_i`$ weakly decreasing, and an isomorphism to the middle degree induction of the character $`\boxtimes_i\det^{e_i}`$ from the indicated Levi subgroup.

## N · Normalized cohomological induction
<!-- 83–84, 87 | A | definitions -->

Let $`\theta`$ be conjugation by $`\mathrm{diag}(I_p,-I_q)`$. For a $`\theta`$-stable parabolic $`\mathfrak q=\mathfrak l+\mathfrak u`$ write $`K_L=K\cap L_{\mathbb R}`$ for the compact subgroup of the real Levi subgroup $`L_{\mathbb R}`$. Let $`\det\mathfrak u=\bigwedge^{\dim\mathfrak u}\mathfrak u`$ for the adjoint action. In the normalization of FPP, inflate an $`(\mathfrak l,K_L)`$-module $`Z`$ along the projection $`\mathfrak q\to\mathfrak l`$ and put

```math
I(Z)=\mathrm{Hom}_{U(\mathfrak q)}
  (U(\mathfrak g),Z\otimes\det\mathfrak u)_{K_L\text{-finite}}.
```

Here one takes the rational $`K_L`$-finite part. The Zuckerman functor $`\Gamma_{K_L}^{K}`$ is right adjoint to restriction from $`(\mathfrak g,K)`$ to $`(\mathfrak g,K_L)`$. Its right derived functors give $`\mathcal R_{\mathfrak q}^j(Z)=R^j\Gamma_{K_L}^{K}(I(Z))`$. We write $`S=\dim(\mathfrak u\cap\mathfrak k)`$, and use $`\mathcal R_{\mathfrak q}^S`$ throughout.

## U · The parabolic, its compact degree and the central character
<!-- 83–84, 87 | N | internal -->

**Proposition.** Each ordered signature determines a block upper triangular parabolic with the specified projection onto its block diagonal. The nilradical is the sum of the earlier-to-later root spaces in the order $`E_{ab}`$ with block index of $`a`$ strictly smaller than that of $`b`$. The compact degree is

```math
S=\sum_{i\lt j}(r_i r_j+s_i s_j).
```

For a character of exponents $`e_i`$, the restored infinitesimal character of the derived module is the union of the strings $`g_i+\rho_{n_i}`$.

**Proof.** Use separate orderings on the two compact rows. The compact Levi is defined by vanishing of the off-block matrix entries. Restriction to the compact Levi is surjective on coordinate rings, so the tangent map is injective. Let $`D`$ be the diagonal matrix whose entry on block $`i`$ is $`i`$. The compact Levi is the centralizer of $`D`$ in $`K_{\mathbb C}`$, since the $`(a,b)`$-entry of the commutator with $`D`$ is the difference of the corresponding block indices times the $`(a,b)`$-entry of the matrix. The centralizer is connected, being the product of the general linear groups of the two row spaces of each block. Its compact real form is Zariski dense, and averaging over that form gives complete reducibility. Differentiating conjugation in the faithful defining representation gives equivariance of the restricted tangent inclusion. The Levi and parabolic subalgebras are stable under this action and contain its tangent image. Thus all three pairs are algebraic Harish–Chandra pairs in the sense of ABPTV. Block projection and inclusion respect their adjoint actions. Conjugation by the Cartan involution preserves the parabolic, and real conjugation exchanges opposite radicals. Counting compact matrix units gives $`S`$. The determinant differential has coefficient $`\sum_{j>i}n_j-\sum_{j<i}n_j`$ on the trace of block $`i`$. Central projection for normalized coinduction and the half-sum shift give the asserted strings. The parameter is unique up to permutation on a nonzero module. $`\square`$

## V · Determinant lines and weak fairness
<!-- 83–84, 87, 99–100 | U | internal -->

**Proposition.** Every one-dimensional algebraic pair module of the Levi has the character $`\boxtimes_i\det^{e_i}`$ for integral $`e_i`$, and is unitarizable. Weak dominance of its differential plus $`\rho(\mathfrak u)`$ on the roots of $`\mathfrak u`$ is equivalent to $`g_i\ge g_j`$ whenever $`i<j`$.

**Proof.** The diagonal compact one-parameter subgroups give units in a Laurent polynomial ring. Such a unit of value $`1`$ at the identity is an integral power. The off-diagonal matrix units are commutators. Their opposite commutators force equal diagonal coefficients on each block. Connectedness identifies the resulting compact action with the product of determinants. The block traces satisfy the skew-adjointness relation for the real conjugation. Finally the shifted differential on a root from block $`i`$ to block $`j`$ is $`g_i-g_j`$. $`\square`$

## X · Classical representation theory
<!-- 82–118 | A | external -->

For cohomological induction use finite length, vanishing in the weakly good range, the good-range theorem, unitarity in the weakly fair range, Trapa’s theorem in the mediocre range and the two forms of the generalized Blattner formula. Induction in stages for full standard modules and identification of the Langlands parameters of the designated constituent are external hypotheses. The proof below identifies the constituent in induction from separated blocks.

Both principal theorems use the standard algebraic pair, normalized real inductions, lowest compact types at exponent zero, the two Weyl group comparisons, the standard submodule theorem, the equivalence of the two realizations of a standard module and finite length of cohomological induction.

## M · Compact cohomology and inequalities for occurring types
<!-- 83–86, 87–89, 115–117 | U | internal -->

**Proposition.** A compact type occurring in $`\mathcal R^j_{\mathfrak q}(Z)`$ admits a nonzero equivariant relative cochain in degree $`j`$. If $`Z`$ is the determinant line, any weakly decreasing scalar on the ordered blocks gives an upper bound on the inducing weight, including the noncompact determinant shift, by the maximum of that scalar on the compact type.

**Proof.** Restrict the Lie action to the compact subalgebra and compute compact multiplicity spaces by the projective resolution for relative cohomology. A nonzero class has a nonzero cochain. The compact exterior degree accounts for at most the compact part of the determinant shift. The opposite nilradical in the Poincaré–Birkhoff–Witt decomposition gives the remaining bound. Ordering the two highest weight rows gives their maximum against the chosen scalar. $`\square`$

## O · Refining a block and recovering compact inductions
<!-- 83–84, 87–91, 117–118 | V M X | internal -->

Call the ordered columns **admissible** if $`2(g_i-g_j)\ge -|n_i-n_j|`$ for $`i<j`$. Equivalently

```math
e_i-e_j\ge-\max(n_i,n_j)-\sum_{i\lt k\lt j}n_k.
```

Thus a weakly fair list is admissible, and an admissible list satisfies the mediocre range inequalities.

**Proposition.** A consecutive admissible segment can be induced first, with its central shift removed. The result can then be induced with the other blocks in their original order.

**Proof.** The inner and outer radicals partition the roots of the refined radical. Block projection, compact restriction and the inducing character agree under refinement. The determinant differentials and the compact degrees add. Let $`p`$ and $`q`$ be the outer and inner middle degrees, respectively. The determinant of the full nilradical is the product of the two determinant characters. The universal property of coinduction therefore identifies normalized coinduction with successive coinduction. Restricting to the Levi blocks identifies the intermediate derived functors with the inner cohomology tensored by the characters on the unchanged blocks. This identification extends to the parabolic since the omitted matrix entries are commutators with a diagonal element acting by a scalar. By Trapa’s theorem the intermediate cohomology vanishes outside degree $`q`$. The composition theorem for right derived functors now identifies the cohomology in degree $`p+q`$ with the outer cohomology in degree $`p`$ of the surviving module. $`\square`$

When one compact rank vanishes, the dominant weight of an occurring compact type determines singleton columns. The highest weight vector supplies the middle cochain. Concentration and irreducibility identify the induced module with the original simple module. Pure compact factors with the same exponent can be merged.

## F · Results shared with the first part
<!-- 18–80 | A X | internal -->

A list $`T`$ is a multiset of unordered pairs of endpoints on a lattice of step one. Order the endpoints of each pair as $`u_i\ge v_i`$. Its angular weight is $`u_i+v_i`$ and its real exponent is $`(u_i-v_i)/2`$. At sufficiently large compatible upper rank, the designated simple constituent of normalized principal induction has lowest compact type $`(0\mid\gamma)`$, with $`\gamma`$ the decreasing angular weights. Normalize the opposition form on this type. A list is called **positive** if the form on every angular weight space of every rational compact representation is positive semidefinite for every compatible ordering. Equivalently, the form is positive definite after passage to the quotient by its radical.

The proof uses the polynomial identities on $`W_T`$, the quotient by the radical of the opposition form, the first auxiliary tests, extremal row deletion, equal angular weights and the positivity criterion for lists.

## I · Recognition by the polynomial on invariants
<!-- 82–84 | F | internal -->

Write $`W(Y)=Y^{U(p)}`$, $`c=(p-q+1)/2`$ and denote the matrix of Lie algebra generators by $`\left(\begin{smallmatrix}A_0&R\\S&D_0\end{smallmatrix}\right)`$. On $`(\mathbb C^q)^*\otimes W(Y)`$ put

```math
P_Y(z)=(c-z)(c-z-p)I+(c-z)D_0-SR.
```

**Lemma.** For an irreducible module with $`W(Y)\ne0`$, the coefficient action of $`D_0`$ and $`P_Y`$ is simple. An isomorphism of two such spaces intertwining these operators at the same argument determines an isomorphism of the original modules.

**Proof.** The invariant enveloping algebra acts by the indicated coefficients. If the simple modules were nonisomorphic, simultaneous density would send a nonzero vector of the graph of the intertwiner to a nonzero vector in just the first summand. Compression to upper invariants preserves the graph, a contradiction. $`\square`$

## E · Upper enlargement and the positive list
<!-- 84–86 | I V M X | internal -->

**Proposition.** Suppose $`p\le q`$, $`p+q>0`$ and $`X`$ is simple, unitarizable and of shifted integral character. If $`W(X)\ne0`$, there is a positive list $`T`$ of $`q`$ pairs representing its polynomial action. In integral labels its endpoints form the multiset

```math
\{a-p:a\in L\}\ \sqcup\ \{0,\ldots,q-p-1\}.
```

Adding $`c=(p-q+1)/2`$ restores the actual endpoints.

**Proof.** Adjoin two upper compact factors of size $`m`$ with exponents $`-q,q`$. In the relative complex the minimum central grade of the normalized coinduced module meets the maximum exterior grade in the compact middle degree only. Put $`V=Z\otimes\det\mathfrak u`$. The parabolic Poincaré–Birkhoff–Witt decomposition gives a $`\mathfrak q`$-equivariant map $`U(\mathfrak g)\otimes_{U(\mathfrak l)}V\to V`$ carrying $`1\otimes v`$ to $`v`$. By the adjunction for rational coinduction, its transpose, restricted to $`1\otimes V`$, gives a Levi-equivariant section of evaluation at $`1`$. The grade bound makes evaluation injective on the extremal subspace. The lower action and the operator $`SR`$ descend with the correction required by the change in $`c`$. Thus the original polynomial is preserved at the same argument.

At sufficiently large $`m`$ the module generated by an invariant vector has finite compact multiplicities. Simplicity on invariants gives a simple factor retaining the entire invariant space. The block coordinates force the residual compact string. Multiplicity one on the prescribed lowest type identifies the principal series quotient. Transport of the forms and normalization on that type give positivity. $`\square`$

## Y · Exterior tensor products and central projection
<!-- 83–84, 92–93 | O X | internal -->

Consider the abelian group on isomorphism classes of simple Harish–Chandra modules, ordered by their multiplicities. Take the alternating sum of the normalized cohomological inductions with sign $`(-1)^{j-S}`$ in degree $`j`$. For an admissible character this is the class of the actual middle degree module.

**Lemma.** Tensoring by an exterior power and projecting onto a generalized infinitesimal character preserves the coefficientwise order. If $`f`$ is a strictly increasing integral function with $`f(a)\ge a`$, simultaneous substitution $`a\mapsto f(a)`$ can be effected on the finite set of labels by successive such projections.

**Proof.** Tensoring by a finite-dimensional representation is exact. For cohomological induction, filter the tensor factor by parabolic submodules on whose successive quotients the nilradical acts trivially. Exactness of normalized coinduction and the long exact sequence of derived functors give additivity of the alternating sum. The tensor identity therefore reduces to multiplication of the Levi character by the exterior character. The corresponding filtration for the real parabolic gives the identity for the principal series. Projection onto a generalized infinitesimal character retains precisely the constituents with that character, so preserves the order.

A step raises every entry at or above a chosen cut $`t`$ by one. Its exterior degree is the number of selected entries. Maximizing the sum of the squared distances from $`t`$ forces precisely those entries, including all occurrences of a repeated value at the cut. A finite succession of steps gives the desired substitution. Apply the same operations on the real and cohomological induction sides. $`\square`$

## C · Interchanging and merging columns
<!-- 87–91 | E O Y | internal -->

**Lemma.** For a containing column of signature $`(r,s)`$ and a contained one of signature $`(u,v)`$, if $`r\ge v`$ and $`s\ge u`$, the contained string can be placed first with signature $`(v,u)`$. The other string acquires signature $`(r+u-v,s+v-u)`$.

For columns with strictly decreasing tops and bottoms whose overlap is $`s+v>0`$, use the union and intersection with signatures $`(r+u-s,s)`$ and $`(s,v)`$. Consecutive pure compact strings are treated by compact merging.

**Proof.** For the two rectangular spaces the Cauchy decomposition gives two partitions. Multiply the finite compact test by the alternating exterior character of the dual compact radical. Factoring the compact denominator into Levi and complementary factors gives the shifted alternating sum (115). The admissible terms determine the indicated compact types. In the two-value comparison, the unordered endpoint multiset and the two possible angular sums determine the pairs by successive reflections. Recognition and exterior translation give the local isomorphisms. Induction in stages preserves them in an exterior sequence. $`\square`$

## W · The compact character and signed matchings
<!-- 91–95 | E Y | internal -->

For an ordered list $`J`$ of signature $`(q,q)`$ append a pure upper column with label interval $`B=[b,b+h-1]`$ containing every label of $`J`$. Put $`p=q+h`$ and $`k=q-b`$. The translation by $`k`$ makes the appended string $`\rho_h`$ in the restored coordinates. In each original column assign its labels bijectively to its upper and lower slots. Match each upper slot with a lower slot of a strictly later column. A matching gives a multiset of pairs of labels. Its sign is the sign of the permutation of the distinct labelled occurrences, relative to a fixed enumeration.

Let $`f:\mathbb Z\to\mathbb Z`$ be strictly increasing, with $`f(x)\ge x`$ for all $`x`$. Replace each original or appended label $`x`$ by $`f(x)+k`$. The upper compact test has entries $`f(x)-x`$ for $`x\in B`$, together with $`q`$ zeros, arranged in decreasing order. A matched pair $`(x,y)`$ has angular weight $`f(x)+f(y)+2k+1-p-q`$.

**Proposition.** For this upper compact test and a lower highest weight $`\eta`$, the translated Euler multiplicity is, up to a common nonzero factor, the signed sum over these matchings of the weight multiplicity in the compact representation with highest weight $`\eta`$ at the translated angular sums.

**Proof.** Use the compact Euler integral with the two finite Weyl character formulas. In increasing column order choose distinct positive radii for the lower variables. For an upper slot in a given block use radius $`d+1/2`$, where $`d`$ counts the lower slots in strictly earlier blocks. The lower radii are $`1,\ldots,q`$. The circle means of the rational factors are Laurent coefficients. Partial fractions and inversion of the circle distinguish poles on opposite sides. The Weyl denominators cancel with the compact exterior factors. Row operations on the resulting determinant and the Vandermonde identity isolate the appended column. Equal-column terms cancel by a sign-reversing interchange. The lower integral extracts the asserted weight multiplicity. $`\square`$

## P · Identification by the least supported list
<!-- 91–95 | C W | internal -->

A list $`\Pi`$ is **supported** if the sum of permutation signs over its matching terms is nonzero. The terms giving the same multiset of unordered pairs are combined before this test. For integers $`a,b`$ let $`F_\Pi(a,b)`$ count orientations $`(x,y)`$ with $`x\ge a`$ and $`y\ge b`$, counting a loop twice. A supported list $`T`$ is **least** if $`F_T(a,b)\le F_\Pi(a,b)`$ for every supported $`\Pi`$ and all $`a,b`$.

**Theorem.** For an admissible list of columns of signature $`(q,q)`$ with nonempty support there is a unique least list. For any covering upper column and a list $`T`$ with the prescribed multiset of endpoints, the enlarged induction represents $`T`$ if and only if $`T`$ is least. We say that the columns **realize** $`T`$ if this representation holds for every covering upper column.

**Proof.** The signed sum is the alternating matching expansion used in §23, with an overall normalization immaterial to its support. Strictly increasing translations separate unordered pair sums. Compact weight triangularity detects a surviving term. The principal series bound under further translations with jumps at $`a,b`$ gives the inequalities for $`F_T`$. Finite differences recover the multiset of pairs from these counts. The resulting characterization is independent of the covering column. $`\square`$

## G · Exterior powers and the rank inequalities
<!-- 95–99, 112–113 | E | internal -->

A forward chain starting at $`t`$ uses consecutive endpoints from distinct pairs. Visit the blocks of equal angular weight in decreasing order, taking as many successive values as possible in each block. Denote its last value by $`x`$ and the list after raising the selected endpoints by one by $`T^+`$. A forward interval $`[t,x]`$ also requires the auxiliary polynomial form at $`t`$ to be positive semidefinite. A reverse interval is obtained by negating the endpoints and reversing the interval. Values here are in the integral coordinates of the list.

**Proposition.** For a positive list and a nonempty forward interval, the shifted list is positive, its forward form at $`t+1`$ is positive semidefinite, and its reflected form at $`-x-1`$ is positive semidefinite. Now suppose $`0<p`$, $`2p<q`$ and the list represents the upper invariants of a unitarizable irreducible Harish–Chandra module for $`U(p,q)`$ in the coordinates above. Write $`r,s`$ for the numbers of unused pairs in the chain starting at $`0`$ and the reverse chain ending at $`q-p-1`$. Then $`r,s\le p`$. If $`r,s<p`$, the reflected form of the first shifted list at $`p-q+1`$ is positive semidefinite.

**Proof.** Apply the commuting entries of the upper-right matrix block to alternating tensors. Their Gram pairing is the exterior form, by induction using the lower-left commutation relations. Degrees above $`p`$ vanish. The last surviving degree and the mixed contraction give the two sign comparisons, including the case in which one Gram form has a radical. $`\square`$

## D · Returning a shifted list by a determinant twist
<!-- 99–100, 105–107 | G I V | internal -->

**Lemma.** In the determinant degree, the exterior construction transports the coefficient action under the determinant twist. In particular, if a shifted list is represented at the rank complementary to the length of the selected interval, the reverse chain and the inverse determinant operation recover the original list.

**Proof.** Evaluate the alternating product of the commuting entries of $`R`$ on the top exterior component. Its compact transformation is the determinant. Commuting the lower-left entries through this product gives the action of the lower block and of $`SR`$ on its image. Comparison of the Gram forms identifies the radical and hence gives the coefficient identity on the quotient. Apply the calculation to the reflected action and use exact reversal of the chain. $`\square`$

## B · Consecutive labels and the balance at a column
<!-- 100–102 | P | internal -->

For columns $`A`$ set $`e(A)=\sum_{i\in A}(r_i-s_i)`$. Say that no pair crosses $`[y,z]`$ if no pair has one endpoint below $`y`$ and the other above $`z`$.

**Proposition.** In a least list there are distinct pairs containing the consecutive labels of any one column with their partners in strictly decreasing order. Suppose $`[y,z]`$ is a column of signature $`(u,s)`$ and no pair crosses it. After the permissible reorderings write the columns as $`A,[y,z]^{(u,s)},B`$ with all entries of $`A`$ at least $`y`$ and all entries of $`B`$ at most $`z`$. Then $`e(A)=s`$ and $`e(B)=-u`$.

**Proof.** For a multiset of pairs $`\Pi`$ use the integer $`\sum_{(x,y)\in\Pi}xy`$. On the support the least list is the unique minimum, by summing the rectangle counts. Laplace expansion and descent in this integer give the requisite divisibility by an antidiagonal term of a minor. The resulting run excludes columns passing through both ends of the prescribed interval. In the signed matching sum mark a pair bypassing the column. Interchanging marked slots, with a three-slot exchange when required, cancels these contributions. Counting the remaining slots gives the balance. $`\square`$

## R · Reversing a shift and returning a column
<!-- 102–107 | B D | internal -->

**Lemma.** A forward interval of a positive list is not crossed by a pair. The shifted interval admits exact reversal. Suppose $`A,[t,x]^{(u,s)},B`$ is separated with $`e(A)=s`$. Removing this column and interchanging the two ranks of every column of $`A`$ gives induction data for $`U(q-|[t,x]|,q)`$.

**Proof.** Apply extremal row deletion and the auxiliary polynomial tests to exclude a pair across the interval. The signs for exterior powers give the reverse sign and the chain comparison proves reversal. Induction in stages and the two-column identities identify the separated presentation with the induction at the smaller rank, with the required central shift. Undoing the determinant shift returns the original interval while retaining the other prescribed strings. For a greatest endpoint and greatest partner, the signed expansion supplies the separate insertion rule. $`\square`$

## H · Simultaneous prescription of reverse intervals
<!-- 107–111 | R | internal -->

**Theorem.** Given a positive list and reverse intervals $`[y_i,z_i]`$ satisfying $`y_i<y_{i+1}`$ and $`z_i+2\le z_{i+1}`$, there is a realizing sequence containing all the prescribed strings. The signatures of the prescribed columns are determined as part of the construction. Overlapping intervals and the empty family are allowed.

**Proof.** Induct first on the number of pairs and then on the number of prescribed intervals. For an empty family remove a greatest endpoint and its greatest partner, and restore them by the insertion rule. For a nonempty family, handle first the case that the highest interval extends. Otherwise shift it repeatedly, retaining the earlier intervals. An increase in its length reduces to the extension case. If there is no increase, the finite bound for the other labels separates the shifted interval. Apply the induction with one fewer interval, then undo the shifts. $`\square`$

## L · The scalar-row case used in the proof
<!-- 82, 112–115 | H G | internal -->

**Theorem.** Suppose $`0<p`$ and $`2p<q`$. If an irreducible Harish–Chandra module of shifted integral character is unitarizable and has nonzero upper invariants, it admits a weakly fair presentation.

**Proof.** Use the positive list of the upper enlargement. Let $`r,s`$ count the unused pairs in the forward chain starting at $`0`$ and the reverse chain ending at $`q-p-1`$. Both are at most $`p`$. If $`r=p`$ or $`s=p`$, prescribe the single interval $`[0,q-p-1]`$, using reflection if necessary. Otherwise the mixed inequality permits the simultaneous return of

```math
[0,q-r-1],\qquad [s-p,q-p-1].
```

Separate the specified column or columns, return to the original rank, and sort by the centers. The resulting nonzero weakly fair module represents the same list. Recognition identifies it with the given module. $`\square`$

## J · The two exterior lower factors
<!-- 115–116 | O M X | internal -->

Let $`p,q>0`$, $`a=p`$, and let $`X`$ be an irreducible Harish–Chandra module for $`U(p,q)`$ with shifted integral infinitesimal character. In $`U(p,q+2a)`$ induce $`\det^M\boxtimes X\boxtimes\det^{-M}`$ from $`U(0,a)\times U(p,q)\times U(0,a)`$ in compact middle degree. Denote the result by $`J_M(X)`$. Its infinitesimal character is

```math
E_M\sqcup\Lambda(X)\sqcup(-E_M),\qquad E_M=M+(p+q+a)/2+\rho_a.
```

In integral labels these three parts are $`[M+N+a,M+N+2a-1]`$, $`L+a`$ and $`[-M,-M+a-1]`$. Thus both gaps exceed one, giving the good range, if

```math
M\gt 0,\qquad -M\lt l\lt M+N-1\quad(l\in L).
```

**Lemma.** For every integer $`M`$, the inducing module $`Z=\det^M\boxtimes X\boxtimes\det^{-M}`$ is an irreducible Harish–Chandra module for the Levi pair.

**Proof.** Identify the space of $`Z`$ with that of $`X`$ by choosing nonzero vectors in the two determinant lines. The projection of the Levi algebra onto the middle block is surjective, and the two exterior blocks act by scalars. Every Levi-stable subspace is therefore stable under the Lie algebra of the middle block. Since its compact complexification is connected, the irreducibility of $`X`$ gives the dichotomy $`0`$ or $`Z`$. The submodule generated by a nonzero vector is thus all of $`Z`$, which proves finite generation. For any finite-dimensional rational representation $`V`$ of the compact Levi, restriction of equivariance to the middle compact factor embeds the compact Levi homomorphisms from $`V`$ to $`Z`$ into $`\mathrm{Hom}_{K_{\mathbb C}}(V|_{K_{\mathbb C}},X)`$. The latter is finite dimensional by admissibility of $`X`$ and complete reducibility of $`V|_{K_{\mathbb C}}`$. $`\square`$

**Lemma 30.1.** For every dominant integral weight $`(\alpha\mid\beta)`$ and all sufficiently large integers $`M`$,

```math
[J_M(X):(\alpha\mid(M+p)^a,\beta,(-M-p)^a)]=[X:(\alpha\mid\beta)].
```

Also $`J_M(X)^{U(p)}\ne0`$ for all sufficiently large $`M`$.

**Proof.** The Cauchy decomposition for the two noncompact rectangular spaces forces the first exterior weights to be at least $`M+p`$ and the last to be at most $`-M-p`$. In the shifted compact alternation only the identity permutation can satisfy these inequalities and Levi dominance. For the displayed weight the partitions vanish and the two Schur factors are trivial, proving the equality. Starting instead with one occurring compact type of $`X`$, use the positive and negative parts of its upper weight for the two partitions. The Cartan summand gives an occurrence with trivial upper row. $`\square`$

## S · Removing the two exterior strings
<!-- 117–118 | J O M | internal -->

**Proposition.** In the setting of Lemma 30.1 choose one occurring type $`(\alpha\mid\beta)`$ of $`X`$. In addition to the two gap inequalities assume

```math
|\alpha_i|\le b,\qquad |\beta_j|\le M+p,\qquad b+p+p(q+3p)\lt M
```

for some $`b\ge0`$ and all $`i,j`$. A weakly fair presentation of $`J_M(X)`$ gives a nonzero weakly fair module $`V`$ in the original pair with infinitesimal character $`\Lambda(X)`$ and $`J_M(V)\simeq J_M(X)`$.

**Proof.** The two gaps divide the strings of the presentation into three families. Weak decrease of the centers places the families in the prescribed order. Apply the central inequalities for the enlarged type of Lemma 30.1 at each exterior cut. The sums in the two outer families must be at least $`aM`$ and at most $`-aM`$, respectively. After shifted permutation, each upper entry has absolute value at most $`b+p`$ and each lower entry at most $`M+q+3p`$. If an outer family contained $`u\ge1`$ upper entries, the absolute value of its sum would be bounded by

```math
u(b+p)+(p-u)(M+q+3p)\lt pM,
```

a contradiction since $`a=p`$. Both outer families are therefore entirely lower. Compact merging and induction in stages give the exterior determinant characters and the middle induction. Nonvanishing of the original induction forces that of the middle one. $`\square`$

## K · Recovering the original module
<!-- 116–117 | J X | internal -->

**Lemma.** Let $`X,V`$ be irreducible Harish–Chandra modules for $`U(p,q)`$ with the same shifted integral infinitesimal character, recorded by $`L`$. Suppose $`J_M(X)`$ and $`J_M(V)`$ are irreducible and isomorphic for one positive integer $`M`$ satisfying $`-M<l<M+N-1`$ for all $`l\in L`$. Then $`X\simeq V`$.

**Proof.** Choose real block parameters for each module. The compact determinant characters have explicit one-row parameters. The separation inequalities imply that their restored blocks occur entirely before and after the middle blocks. For the three successive groups of sizes $`m,N,m`$ the corrections to the doubled contents are $`N+m,0,-(N+m)`$. The local standard parameters keep the split differentials and determinant weights. The compact degrees add. By induction in stages for the full standard modules, their product induces to the full ambient standard module.

Each local constituent is a subquotient of the corresponding negative standard module. The separation inequalities put their product and its subquotients in the weakly good range. Vanishing outside the middle degree and the long exact sequence therefore preserve the subquotient in that degree. The relative cochains give occurrence of the shifted compact type. Choose a simple factor containing it. The compact norm bound makes this a lowest type, and the change of chamber recovers the prescribed label with all its continuous exponents and orientations. Irreducibility of the enlarged induction identifies it with this factor.

Record the multiset of positive real exponents with their compact characters and the tempered parameter left after removing those entries. Equality of the enlarged Langlands parameters gives equality in each of these two multisets. Cancel the common exterior data. Langlands uniqueness for the original pair gives $`X\simeq V`$. $`\square`$

## T · Theorem 1.3 and Corollary 1.4
<!-- 3, 117–118 | L K S X | target -->

**Theorem 1.3.** Let $`X`$ be an irreducible Harish–Chandra module for $`U(p,q)`$ whose infinitesimal character belongs to $`\rho_{p+q}+\mathbb Z^{p+q}`$ up to permutation. Then $`X`$ is unitarizable if and only if there are a $`\theta`$-stable parabolic and a one-dimensional unitary character in the weakly fair range such that

```math
X\simeq A_{\mathfrak q}(\lambda).
```

**Proof.** The weakly fair unitarity theorem proves the converse. For the forward direction, the compact case follows by cohomological induction from a Borel subalgebra. Otherwise choose $`M`$ as in Lemma 30.1 and the exterior signature estimate. The enlarged module is irreducible and unitary in the good range. It has nonzero upper invariants and $`q+2p>2p`$. The scalar-row case gives a weakly fair presentation. Removing the exterior strings produces $`V`$ as above. Cancellation at this same $`M`$ gives $`X\simeq V`$, hence the required presentation. $`\square`$

**Corollary 1.4.** Under the hypotheses and normalization of Theorem 1.1, the first signature tests, unitarizability and a nonzero weakly fair character presentation are equivalent.

**Proof.** Combine Theorems 1.1 and 1.3. $`\square`$
