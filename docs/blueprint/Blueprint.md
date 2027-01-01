# First signatures and unitarity for $`U(p,q)`$

**Blueprint for Theorem 1.1.** The references to sections, equations and pages refer to the manuscript dated 14 December 2026. The arrows point from a prerequisite to the assertion that uses it. The formal proof uses the reduction of a single negative square, the deletion argument of Section 10 and the direct comparison in degree one. Some auxiliary statements of the paper are stronger than the assertions needed here. Each entry specifies the scope of the corresponding proof. Theorem 1.3 and the converse in Section 19 are independent of this deduction.

## A · Algebraic setting
<!-- 1–2 | | definitions -->

Let $`p,q\geq 0`$, $`N=p+q`$, $`J=\mathrm{diag}(I_p,-I_q)`$, and $`G=U(p,q)`$. Use the algebraic Harish–Chandra pair with complex Lie algebra $`\mathfrak g=\mathfrak{gl}_N(\mathbb C)`$, real conjugation $`Y\mapsto-JY^*J`$, and complexified compact group $`K_{\mathbb C}=\mathrm{GL}_p(\mathbb C)\times\mathrm{GL}_q(\mathbb C)`$. We write $`K=U(p)\times U(q)`$.

**Definition.** Let $`\iota:\mathfrak k=\mathrm{Lie}(K_{\mathbb C})\hookrightarrow\mathfrak g`$ be the block diagonal inclusion. A $`(\mathfrak g,K)`$-module in the sense of ABPTV is a complex vector space $`X`$ with a rational action $`\pi`$ of $`K_{\mathbb C}`$ and a complex Lie algebra action $`\sigma`$ of $`\mathfrak g`$ satisfying

```math
d\pi(D)=\sigma(\iota D),\qquad
 \pi(k)\sigma(Y)=\sigma(\mathrm{Ad}(k)Y)\pi(k)
```

for all $`D\in\mathfrak k`$, $`k\in K_{\mathbb C}`$ and $`Y\in\mathfrak g`$. A morphism intertwines both actions. The module is irreducible if it is nonzero and has no nonzero proper subspace stable under both actions. It is a Harish–Chandra module if it is finitely generated over $`U(\mathfrak g)`$ and $`\dim_{\mathbb C}\mathrm{Hom}_{K_{\mathbb C}}(V,X)<\infty`$ for every irreducible rational $`K_{\mathbb C}`$-module $`V`$.

We use forms conjugate-linear in the first argument. An invariant Hermitian form is $`K`$-invariant and makes the real Lie algebra act by skew-adjoint operators. A module is unitary if it admits a positive definite invariant Hermitian form.

Write $`\rho_d=((d+1-2i)/2)_{i=1}^{d}`$ and $`\rho_K=(\rho_p\mid\rho_q)`$. A weight $`\mu=(\alpha\mid\beta)`$ is dominant integral if its rows are weakly decreasing integer sequences. Denote the corresponding simple compact type by $`V_\mu`$, its full isotypic component by $`X[\mu]`$, and $`\mathrm{Hom}_K(V_\mu,X)`$ by $`X_\mu`$. A lowest type minimizes $`\|\mu+2\rho_K\|^2`$ among the occurring types. An infinitesimal character is represented by $`\Lambda`$ when the center acts through the central character of the Verma module of highest weight $`\Lambda-\rho_N`$.

## T · Theorem 1.1
<!-- 2, 82 | A N R L | target -->

**Theorem 1.1.** Let $`X`$ be an irreducible Hermitian Harish–Chandra module for $`U(p,q)`$ with real infinitesimal character in the permutation orbit of $`\rho_N+\mathbb Z^N`$. Fix a lowest type $`\tau`$ with $`\dim X_\tau=1`$. Normalize the invariant form $`H`$ so that it is positive on $`X[\tau]`$. Let $`e_i,f_j`$ denote the coordinate vectors in the first and second rows. Then $`X`$ is unitary if and only if $`H`$ is nonnegative on the whole of $`X[\lambda]`$ for every dominant weight in the following set.

```math
\begin{aligned}
\mathcal F(\tau)={}&\{\tau\pm(e_i-f_j):1\leq i\leq p,\ 1\leq j\leq q\}\\
 &{}\cup\{\tau+e_i-e_k:1\leq i\lt k\leq p\}\\
 &{}\cup\{\tau+f_j-f_l:1\leq j\lt l\leq q\}.
\end{aligned}
```

**Proof.** Suppose first that $`X`$ is unitary. The invariant form is a real scalar multiple of a positive definite invariant form by irreducibility and Schur's lemma. Its restriction to the nonzero component $`X[\tau]`$ fixes the scalar to be positive. All the stated tests follow.

Conversely, suppose that the first tests hold. In compact rank irreducibility gives a single compact type, so positivity on $`X[\tau]`$ suffices. Otherwise, if some $`X[\lambda]`$ contains a vector of negative square, the reduction in Corollary 4.3 gives a normalized irreducible module $`Z`$ for $`U(P,Q)`$, with lowest type $`(0^P\mid\zeta)`$ and $`P-Q\geq|\zeta_j|`$ for all $`j`$. All first tests in the lower row hold for $`Z`$, and some full isotypic component fixed by $`U(P)`$ contains a vector of negative square. The realization of Section 5 and Theorem 18.1 give positivity on that component, a contradiction. Hence the form is nonnegative on every full isotypic component of $`X`$. Each restriction is nondegenerate by orthogonality and irreducibility. Since every vector is a finite sum of isotypic components, the form is positive definite. $`\square`$

## N · Invariant forms and multiplicity spaces
<!-- 2, 82 | A | standard -->

Choose an invariant positive metric on $`V_\lambda`$. For an orthonormal basis $`(u_i)`$ define

```math
H_\lambda(S,T)=(\dim V_\lambda)^{-1}\sum_i H(Su_i,Tu_i).
```

Write $`n^\pm(X_\lambda)`$ for the positive and negative indices of this form.

**Lemma.** A nonzero invariant Hermitian form on a simple Harish–Chandra module is nondegenerate. Two such forms positive on the same nonzero isotypic component differ by a positive real scalar. Moreover $`n^-(X_\lambda)=0`$ if and only if $`H`$ is nonnegative on $`X[\lambda]`$.

**Proof.** The radical is a submodule. On each finite isotypic component Schur orthogonality identifies the restriction with the tensor product of the compact metric and $`H_\lambda`$. Distinct components are orthogonal. The two forms give isomorphisms to the restricted Hermitian dual. Schur's lemma makes their ratio scalar, and evaluation on the common positive component fixes its sign. Every vector has finite compact support. A nonnegative nondegenerate Hermitian form is positive definite. $`\square`$

**Lemma.** Every surjective morphism of $`(\mathfrak g,K)`$-modules has a $`K_{\mathbb C}`$-equivariant linear section. Every proper $`\mathfrak g`$-stable subspace $`W`$ of a Harish–Chandra module $`T`$ is contained in the kernel of a surjective morphism from $`T`$ to an irreducible Harish–Chandra module.

**Proof.** Rational representations of the reductive group $`K_{\mathbb C}`$ are semisimple. Lifting the identity of the target gives the section. Differentiation shows that this section commutes with every matrix unit within either diagonal block. For the second assertion, finite generation over $`U(\mathfrak g)`$ gives a maximal proper submodule $`M`$ containing $`W`$. Indeed, the union of a chain of proper submodules cannot contain a finite generating set. The connectedness of $`K_{\mathbb C}`$ and the differential equation in the definition imply that $`M`$ is $`K_{\mathbb C}`$-stable. Hence $`T/M`$ is a simple quotient of the pair. It is finitely generated, and the compact section embeds each of its compact multiplicity spaces into the corresponding space of $`T`$. $`\square`$

**Lemma.** Let $`X`$ be an irreducible Harish–Chandra module. For every finite-dimensional subspace $`S\subseteq X`$ and every $`T\in\mathrm{End}_{\mathbb C}(X)`$ there exists $`u\in U(\mathfrak g)`$ such that $`ux=Tx`$ for all $`x\in S`$.

**Proof.** As $`K_{\mathbb C}`$ is connected, every $`\mathfrak g`$-stable subspace is $`K_{\mathbb C}`$-stable, and every endomorphism commuting with $`\mathfrak g`$ commutes with $`K_{\mathbb C}`$. Thus $`X`$ is simple over $`U(\mathfrak g)`$. An endomorphism in the commutant preserves each isotypic component. Choose a nonzero such component. Its finite dimension gives an eigenvector, which generates $`X`$ over $`U(\mathfrak g)`$. Hence the commutant consists of scalars. The Jacobson density theorem, applied to a basis of $`S`$, proves the assertion. $`\square`$

## B · Changes by one root
<!-- 5 | A | internal -->

Let $`\varepsilon_1,\ldots,\varepsilon_N`$ be the concatenated coordinate vectors. The center fixes the total weight of every occurring type. Set $`\Delta(\lambda,\mu)=\tfrac12\sum_i|\lambda_i-\mu_i|`$.

**Lemma.** The occurring dominant weights at distance one from $`\tau`$ are exactly the occurring dominant members of $`\mathcal F(\tau)`$.

**Proof.** Equal total weight and distance one force one increment and one decrement of size one. Within a row $`\alpha`$, for $`i<k`$ the change $`-e_i+e_k`$ changes the squared norm by $`2(\alpha_k-\alpha_i)-4(k-i)+2<0`$. Such a type cannot occur. The same calculation applies to the other row. $`\square`$

## C · The partial sum inequality
<!-- 5, 7–9 | B X1 | internal -->

Put $`S=S(k,t)=\{1,\ldots,k\}\cup\{p+1,\ldots,p+t\}`$ and $`\mu(S)=\sum_{i\in S}\mu_i`$. The $`\lambda_a`$-datum groups the coordinates of a lowest type into blocks in the notation of Wong–Zhang, Definitions 2.1, 2.2 and 2.5, in decreasing order of content.

**Lemma 2.2.** For an initial union $`S`$ of blocks, every occurring $`\lambda`$ satisfies $`\lambda(S)\geq\tau(S)`$. If $`\alpha_1=\cdots=\alpha_k>\alpha_{k+1}`$, take the blocks before the one containing $`\alpha_{k+1}`$. For $`t<q`$ the first remaining lower shifted coordinate is at most the first remaining upper shifted coordinate plus one.

**Proof.** Let $`H`$ be the block diagonal matrix with entries $`1`$ on $`S`$ and $`0`$ elsewhere, and let $`\tau_0`$ denote the lowest weight prescribed by the block datum. The coinduced module has $`H`$-weights bounded below by $`\tau_0(S)+c`$, where $`c`$ is the trace of $`H`$ on the compact part of the nilradical. Indeed, the inducing character gives this value after normalization, and the opposite root vectors have nonpositive $`H`$-weights. The exterior factor of the relative cochains contributes at most $`c`$ to the source of a nonzero equivariant map, while the compact type contributes at most $`\lambda(S)`$. Thus $`\lambda(S)\ge\tau_0(S)`$. For the prescribed lowest type, summation by parts against the strictly decreasing block centers forces equality of every block total. The nonnegative summands $`d_i^2+\sigma_i\epsilon_jd_i`$ in Section 2.3 allow precisely changes of orientation on parallelograms. Formula (5) then gives (6). $`\square`$

## D · The two additional tensor factors
<!-- 6–7 | B N X1 | internal -->

**Lemma 2.1.** Suppose all occurring types satisfy $`\lambda(S)\geq\tau(S)`$ and the first tests at $`\tau`$ hold. For $`i\in S`$, $`j\notin S`$ assume $`\delta=\tau-\varepsilon_i+\varepsilon_j`$, $`\tau-\varepsilon_i`$ and $`\tau+\varepsilon_j`$ are dominant. Every dominant $`\delta+\varepsilon_k-\varepsilon_l`$ with $`k\in S`$, $`l\notin S`$ has positive multiplicity form.

**Proof.** Put $`C=\mathbb C^p\oplus\mathbb C^q`$. In $`\mathrm{Hom}_K(V_\delta,C^*\otimes C\otimes X)`$ contraction vanishes since $`X_\delta=0`$. The two algebras generated by the respective signature matrices and the matrices $`(E_{ab})`$, $`(E_{ba})`$ therefore commute. Here $`E_{ab}`$ are the matrix units acting on $`X`$. Jacobson density on the original module and compact averaging give an invariant operator carrying the chosen vector in the line of $`\tau`$ to any specified highest vector. For its principal symbol $`L(X)`$, expand $`\mathrm{tr}(Y L(X)(Z))`$ into products of traces. The matrices $`Y,Z`$ occur once each. A common cycle gives two words acting on the left and right of $`Z`$. Two distinct cycles give a contraction between these words. Unmarked cycles act by scalars on the initial line. Subtracting the lifts of the words reduces the filtration degree, which proves (4) by induction. The two separate cyclic spaces are positive by the first tests and have only this line in common among the contributing compact types. Orthogonality gives the product formula for their pairings. The resulting tensor product surjects isometrically onto the required space.

## E · Oscillator coinvariants
<!-- 9–13 | C X1 X2 | internal -->

Choose integers $`a,b`$ separating the two initial segments from their complements as in (7). Take $`r-s=a-b`$ and $`r,s\geq N`$. The map $`\Phi`$ of (8) subtracts $`a,b`$ in the two rows, interchanges their strictly negative parts, pads with zeros, then subtracts $`p-q`$ from the new lower row. For $`\eta'=(U,0,-V^{\rm rev}\mid (W,0,-Z^{\rm rev})-(p-q)\mathbf1)`$, with $`U,V,W,Z`$ partitions, define

```math
M(\eta')=(\det^a S_U\mathbb C^p\otimes S_Z(\mathbb C^p)^*)\boxtimes
(\det^b S_W\mathbb C^q\otimes S_V(\mathbb C^q)^*).
```

Here $`S`$ with a partition subscript denotes the Schur functor. Let $`\mathcal P`$ be the polynomial oscillator representation of (12), $`X^\vee`$ the contragredient, and $`T=(\mathcal P\otimes X^\vee)_{(\mathfrak g,K)}`$.

**Lemmas 3.2 and 3.3.** There is a surjection $`(M(\eta')\otimes X^\vee)^K\to T_{\eta'}`$. The nonzero module $`T`$ is admissible and generated by a single copy of $`\Phi\tau`$. For sufficiently large $`r,s`$ this is a lowest type and the infinitesimal character is shifted integral.

**Argument in the manuscript.** The inequality (14) bounds the least degree. Cauchy decomposition and elimination of contractions give the surjection in that degree. Compare shifted norms by (17) and compute the center on the two commuting Lie actions as in Section 3.4.

**Argument for Theorem 1.1.** The joint highest weight spaces in the polynomial realization give the compact multiplicities. Evaluation on these spaces and orthogonality give the surjection in (15). The minimum-degree assertion is applied to a simple quotient, as is Przebinda’s infinitesimal-character correspondence. No assertion about the action of the center on the whole lift is needed.

## F · The limiting Hermitian form
<!-- 13–14 | E N X2 | internal -->

**Lemma 3.4.** For sufficiently large $`r,s`$ the integral (19) defines an invariant Hermitian form on $`T`$. For fixed $`U,V,W,Z`$ its pullback along (15) eventually has indices

```math
\sum_\lambda [M(\eta'):V_\lambda]\,n^\pm(X_\lambda).
```

**Argument in the manuscript.** The new pairs of columns multiply the matrix coefficient by $`w(h)^{2m}`$, where $`w(h)=\prod_i(\cosh t_i)^{-1}`$ in Cartan coordinates. After division by the integral of this positive function the measures concentrate on $`K`$. The limiting form on the fixed finite-dimensional source is the orthogonal sum of the multiplicity forms tensored with positive compact metrics. Its nondegeneracy implies eventual constancy of both indices.

## G · Signatures under the lift
<!-- 9–10, 14–16 | D E F | internal -->

**Proposition 3.1.** For sufficiently large $`r,s`$ there is an irreducible Hermitian quotient $`Y`$ with shifted integral infinitesimal character and normalized multiplicity-one lowest type $`\Phi\tau`$. For each prescribed finite family, (10) gives the two indices of $`Y_{\eta'}`$ by the formula of Lemma 3.4. The first tests pass from $`X`$ to $`Y`$. On any prescribed finite set one can arrange $`n^\pm(Y_{\Phi\lambda})\geq n^\pm(X_\lambda)`$ and preservation of $`\Delta`$.

**Argument in the manuscript.** Quotient by the radical. Every proper submodule misses the generating compact type, hence lies in the radical. Nondegeneracy of the pullback gives the two indices on the quotient. For a constituent $`\zeta`$ of $`M(\Phi\tau)`$ set $`c=\tau(S)-\zeta(S)`$. For an occurring contribution $`\theta=\zeta+\varepsilon_h-\varepsilon_l`$ to a first type, (2) gives $`0\leq-c+1_{h\in S}-1_{l\in S}`$. Formula (22) reduces $`c=0`$ to the lowest or first types and $`c=1`$ to Lemma 2.1. The Cartan summand gives the index inequality. Splitting each real coordinate at zero preserves the sum of absolute differences.

**Direct calculation for Section 3.6.** Let $`\theta`$ contribute to the first lifted type $`\eta`$. For each coordinate set $`c_i=a`$ in the upper row and $`c_i=b`$ in the lower row. Let $`\zeta_i`$ be the median of $`\tau_i,\theta_i,c_i`$. Then $`\zeta`$ is dominant integral. Write $`g(x,y)=\sum_i\max(x_i-y_i,0)`$. The partition containments give $`g(\theta,\zeta)\leq1`$ and $`g(\zeta,\theta)\leq1`$, since an outward change must occupy one of the changed positions of $`\eta`$ relative to $`\Phi\tau`$. Also

```math
g(\tau,\zeta)=\tau(S)-\zeta(S)\leq\theta(S)-\zeta(S)\leq g(\theta,\zeta).
```

Hence $`g(\tau,\theta)=g(\tau,\zeta)+g(\zeta,\theta)\leq2`$. In case of equality all four gains between successive weights equal one, by equality of the total weights of $`\tau,\theta`$. Thus $`\zeta`$ and $`\theta`$ have the two changes across $`S`$ required by Lemma 2.1. In the other cases $`\theta`$ equals $`\tau`$ or is at distance one. This argument avoids the intermediate choice in (23).

## I · Making a row constant
<!-- 16–17 | C G | internal -->

**Lemma 4.1.** If the upper row is nonconstant use $`k,t`$ of Lemma 2.2, put $`m=(p-k)+(q-t)`$, and take $`a=\alpha_1`$ and $`b=\beta_{t+1}`$ if $`t<q`$, $`b=\beta_q`$ otherwise. Put $`m=0`$ when the upper row is constant. For sufficiently large ranks $`m(\Phi\tau)<m(\tau)`$ whenever $`m(\tau)>0`$.

**Proof.** The two terminal shifted segments change by the same constant. Inequality (6) puts the preceding lower position at least two above the first shifted upper entry in the terminal segment. The next strict drop in the upper row therefore leaves at most $`(q-t-1)+(p-k)`$ positions. The integer $`m`$ is zero for a constant upper row. $`\square`$

## J · Two final lifts
<!-- 17–18 | G | internal -->

**Proposition 4.2.** Suppose the upper row of the lowest type is zero. Given a finite set of occurring types and $`A>0`$, two lifts, a row interchange and a determinant twist give a group $`U(P,Q)`$ with lowest type $`(0^P\mid\zeta)`$. The prescribed types have images $`(0^P\mid\widehat\lambda)`$ satisfying $`|\widehat\lambda_i|<P-Q-A`$ and the index formula (24).

**Argument in the manuscript.** Use thresholds $`(0,-B)`$ followed by $`(0,C_0)`$ with the strict bounds of Section 4.2. The first operation separates the positive and negative parts of the upper row. The second places them and the remaining row on one side. Apply (10) twice. The Cartan summand occurs once.

## R · Reduction to one compact factor
<!-- 18 | B I J | internal -->

**Corollary 4.3, implication used in Section 20.** Let $`p,q>0`$. Suppose that $`X`$ satisfies the hypotheses and the first tests of Theorem 1.1. If $`X[\lambda]`$ contains a vector of negative square, there exists a normalized irreducible Hermitian Harish–Chandra module $`Z`$ for $`U(P,Q)`$ with shifted integral infinitesimal character and a multiplicity-one lowest type $`(0^P\mid\zeta)`$, with $`P\geq Q`$ and $`|\zeta_i|\leq P-Q`$ for all $`i`$. The lower first compact tests hold for $`Z`$. Some isotypic component $`Z[(0^P\mid\eta)]`$ contains a vector of negative square.

**Proof.** At each step retain the first tests and one specified negative square by Proposition 3.1. Lemma 4.1 decreases the nonnegative integer $`m`$ strictly until the upper row of the lowest type is constant. It remains to make the two upper rows zero and to obtain the required bounds. Let $`a`$ be the common value in the upper row of the lowest type.

Choose $`B\geq\max(0,p-q)`$ so large that every entry of the lower row of either selected type is at least $`a-B`$, and every upper entry is at least $`a+p-q-B`$. With $`S`$ the full set and dividing values $`(a,a-B)`$, the new rank difference is $`B`$, the new upper rows are nonnegative, the upper row of the lowest type is zero, and both lower rows are bounded below by $`-B`$. Choose $`C\geq0`$ bounding all the new entries from above. Take $`S=\varnothing`$ and dividing values $`(0,C)`$. The rank difference becomes $`-C`$, the upper entries belong to $`[-B-C,C]`$, and both lower rows are constant $`-B`$. Finally take $`S=\varnothing`$ and dividing values $`(C,-B)`$. Formula (8) gives zero upper rows and lower entries between $`-B-C`$ and $`C`$. The final rank difference is $`B+C`$. This proves the requisite bounds. $`\square`$

## K · The compact opposition form
<!-- 18–23 | N X1 X3 | internal -->

A list $`\mathcal D`$ consists of $`n`$ pairs $`(u_i,v_i)`$ with $`u_i\geq v_i`$ and endpoints all in $`\mathbb Z`$ or all in $`\tfrac12+\mathbb Z`$. Put $`\gamma_i=u_i+v_i`$ and $`\nu_i=(u_i-v_i)/2`$. Sort by decreasing angular weights $`\gamma_i`$ when discussing highest weights and by decreasing radii $`\nu_i`$ for normalized induction. Take $`D\geq\max_i|\gamma_i|`$, $`p=n+D`$, $`c=(D+1)/2`$, with endpoints in $`c+\mathbb Z`$. In the minimal principal series of (5.1) use the angular characters $`\gamma_i`$, radial parameters $`\nu_i`$ and the trivial representation of $`U(D)`$. Let $`W`$ denote the $`U(p)`$-invariants in the constituent containing $`(0^p\mid\gamma)`$.

**Section 5.1, Lemma 5.2 and Proposition 5.3.** Every module produced by the reduction has such a realization. The lowest type in the induced module is unique of multiplicity one. For each finite-dimensional $`U(n)`$-module $`L`$ with positive compact metric the multiplicity form on $`\mathrm{Hom}_{U(n)}(L,W)`$ is antilinearly isometric, in the unnormalized trace convention, to $`L[\gamma]/\ker H_L`$ with form $`\langle x,H_Ly\rangle`$. Here $`L[\gamma]`$ denotes a torus weight space. The opposition operator $`H_L`$ is the product for the simultaneous sign change on the radial parameters. Sign changes act trivially on the upper invariants. In an exchange the factor on the $`U(2)`$-summand of highest weight difference $`2\delta+2l`$, where $`\delta=|\gamma_i-\gamma_j|/2`$, is

```math
b_l(x)=\prod_{j=1}^l\frac{x-\delta-j}{x+\delta+j}.
```

**Argument in the manuscript.** Compute the blocks of $`(0^p\mid\gamma)`$ by Method II. Bound every other lowest-type norm by compact restriction. Use the two rank-one calculations of (27)–(29), the Knapp–Stein commutant at zero and the Langlands image theorem at positive radii. Take the radical quotient before reading the multiplicities. At a strict angular cut, a maximal partial sum forces all cross-cut raising operators to vanish. This restricts the tests to intervals of complete angular blocks.

## P · The polynomial on invariants
<!-- 23–26 | K X1 | internal -->

Let $`F=\mathbb C^n`$, $`A=F^*`$ and write the matrix of Lie algebra generators in the two rows as $`\left(\begin{smallmatrix}A_0&B_0\\ C_0&D_0\end{smallmatrix}\right)`$. Put $`s=c-z`$ and $`P(z)=s(s-p)I+sD_0-C_0B_0`$ on $`A\otimes W`$. For the list with negated endpoints in reverse order write $`Q`$ for the corresponding polynomial transported to $`F\otimes W`$.

**Proposition 6.1 and Lemma 6.2.** On $`(F\otimes L)[\gamma]`$ the polynomial is $`U(z)T(z)`$, where the lower and upper triangles have diagonal entries $`z-u_i,z-v_i`$, respectively, and strict triangular entries $`-E^L_{ji}`$. Its coefficient entries act irreducibly on $`W`$. For the flip $`\sigma`$ the identity

```math
((z-w)I+\sigma)P_1(z)P_2(w)=P_2(w)P_1(z)((z-w)I+\sigma)
```

holds. Subscripts designate the auxiliary tensor position, with the action on $`W`$ understood.

**Proof.** Use induction in stages and differentiate in the compact picture. Multiply the two identities for the linear factors. Order the upper Lie subalgebra last in a Poincaré–Birkhoff–Witt basis and use invariant contractions to generate the action of the invariant enveloping algebra. $`\square`$

## M · Hermitian products and compressions
<!-- 26 | X4 | internal -->

**Lemma 6.3.** If $`A,B,C`$ are positive semidefinite and $`ABC`$ is Hermitian, then $`ABC`$ is positive semidefinite. For $`U,V\succeq0`$, $`R=R^*`$ and $`URV`$ Hermitian, $`URV\succeq0`$ if and only if $`R`$ has nonnegative form on $`\mathrm{im}U\cap\mathrm{im}V`$.

**Proof.** Use the induced action of $`BC`$ on the quotient by $`\ker A`$, the equality of nonzero spectra of reversed products and the Hermitian spectral theorem. For the second assertion reduce by the two kernels to the intersection of the images. $`\square`$

## S · First auxiliary multiplicities
<!-- 26–28 | P X4 | internal -->

Call a list **positive** if $`W`$ is positive definite. Its **first compact tests** require nonnegativity on each multiplicity of highest weight $`\gamma+e_i-e_j`$ for $`i<j`$ with dominant result. Define $`E(\mathcal D,a)`$ by nonnegativity of the form of $`P(a)`$ on all $`\mathrm{Hom}_{U(n)}(V_{\gamma-e_j},A\otimes W)`$ with dominant $`\gamma-e_j`$. These are the first auxiliary multiplicities. Let $`N_l(t)`$ count occurrences of the endpoint $`t`$ in the first $`l`$ pairs, with multiplicity.

**Lemmas 7.1, 7.2 and Corollary 7.3.** The inverse can have poles only at endpoints and regularity on $`A\otimes V_\gamma`$ implies regularity everywhere. Under the tests and $`2t>\gamma_1+1`$ one has $`N_l(t)-N_l(t-1)\leq1`$ at every block end. Singularity is equivalent to equality for some block end. For a positive list with $`2a\geq\gamma_1`$ at a lattice point, $`E(\mathcal D,a)`$ implies $`P(a)\succeq0`$.

**Proof.** Use (34) to propagate regularity. Take the scalar resolvent on the lowest Pieri lines as in (36). Its pole orders give the counts. The compact Casimir bound and the lattice then exclude singularities above $`a`$. $`\square`$

## Y · Symmetric and exterior powers
<!-- 29–30 | P S M | internal -->

**Lemma 7.4.** For a positive list and a lattice point with $`P(a)\succeq0`$, the products of $`P_i(a+i-1)`$ on $`\mathrm{Sym}^d A\otimes W`$ and of $`P_i(a-i+1)`$ on $`\bigwedge^d A\otimes W`$ are nonnegative for all $`d`$. Write $`S_d(a)`$ for the former product and denote the latter product, extended by zero on the orthogonal complement, by $`L_d(a)`$.

**Proof.** Write $`\epsilon=\pm1`$ and $`B(t)=P(a+\epsilon t)`$. On each compact multiplicity space let $`J`$ denote the transposition of the first two positions multiplied by $`\epsilon`$. Equation (34) at consecutive parameters gives preservation of the required symmetry. On the quotient by the radical of the initial form put $`M=B_1(0)`$ and $`N(t)=B_2(t)`$. Choose a surjective $`F`$ with $`F^*F=M`$. The Hermitian operators $`C(t)=F(tI-J)F^*`$ and $`D(t)=FN(t)F^*`$ commute by (34). Moreover $`D(0)=C(0)^2`$, $`C'(t)=FF^*>0`$, and $`\ker D(t)\subseteq\ker C(t)`$ for $`0<t<1`$ by the invertibility of $`N(t)`$.

We claim that $`D(1)`$ is nonnegative on $`\ker C(1)`$. Suppose a joint unit eigenvector $`v`$ at $`t>0`$ has eigenvalues $`c\leq0`$ and $`d<0`$, respectively. For $`s<t`$ choose a joint unit eigenvector $`w`$ at $`s`$ for which $`\mathrm{Re}(\langle FF^*v,w\rangle\langle w,v\rangle)`$ is at least $`\langle FF^*v,v\rangle/\dim(\mathrm{im}F)`$. Such a vector exists by Parseval's identity. The relation

```math
(c_s-c)|\langle v,w\rangle|^2=(s-t)\mathrm{Re}(\langle FF^*v,w\rangle\langle w,v\rangle)
```

implies $`c_s<0`$. As $`s`$ increases to $`t`$, a convergent subsequence of the chosen vectors has a limit with nonzero pairing with $`v`$, hence with $`D(t)`$-eigenvalue $`d`$. Thus both eigenvalues are strictly negative at some smaller positive parameter. At the infimum of such parameters take a convergent subsequence of the joint unit eigenvectors. The same identity, now with $`s`$ approaching the infimum from the right and $`v`$ the limiting vector, implies $`c<0`$. At zero this contradicts $`D(0)=C(0)^2`$. In the interior the kernel inclusion implies $`d<0`$, contradicting the definition of the infimum. This proves the claim.

Consequently $`N(1)`$ is nonnegative on $`\mathrm{im}M\cap\ker(I-J)`$. Lemma 6.3 gives $`MN(1)(I+J)\succeq0`$. For the next step use the form defined by $`M`$ and replace $`B_i(t)`$ by $`B_i(t+1)((t+1)I+\epsilon(i\,1))`$. Equation (34) and the permutation relations give self-adjointness and the same interchange identity. The new operators are invertible at positive nonintegral parameters. Their initial forms are nonnegative by the two-factor calculation. On the prescribed tensors the additional numerical factors have positive product, so induction proves the assertion. $`\square`$

## O · Adjoining a row
<!-- 30–35 | K P M Y | internal -->

**Lemmas 8.1–8.3 and Proposition 8.4.** For an extra first angular row $`(u,v)`$ and a change of degree $`d`$, let $`\Phi_d`$ be the lowering map of (39), $`G`$ its Gram matrix and $`B,C`$ the products $`S_d(u+1),S_d(v+1)`$ of Section 8.4. The pullback (45) is regular at ties in any fixed radial chamber. When $`G>0`$ and the original form is nonnegative, the negative index on the enlarged multiplicity equals the number of negative products of the joint eigenvalues of $`G^{-1/2}BG^{-1/2}`$ and $`G^{-1/2}CG^{-1/2}`$ on the old radical quotient.

**Argument in the manuscript.** Apply Pieri to the Gram matrix. Factor each of the two strings of exchanges in (46) through the triangular product in (32). Clear the removable singularities before passage to the radical quotient. Simultaneous diagonalization then gives the negative index.

**Lemma (first row in both orders).** Suppose the additional row $`(u,v)`$ has angular value $`b=u+v`$ and radius $`r=(u-v)/2`$. Let $`\eta`$ be the original angular weight. Assume $`b\geq\eta_i`$ and $`u\geq u_i`$ for each old upper endpoint $`u_i`$. Assume also that the new row is first in the inducing order. For each symmetric weight vector $`q`$ there exists a symmetric weight vector $`p`$ such that $`Bp=Cq`$ and $`H_{\rm full}\Phi_d q=H_{\rm old}\Phi_d p`$. Here $`H_{\rm old}`$ acts by the old exchanges on the restriction to the old compact group.

**Proof.** Write $`x=u+1`$, $`y=v+1`$. Let $`U_d,T_d`$ be the ordered products of the two triangular factors at successive parameters $`z,z+1,\ldots,z+d-1`$. Shift the old upper endpoints by $`k`$ and the old lower endpoints by $`-k`$ for an integer $`k\geq0`$. Simultaneously replacing $`z`$ by $`z+k`$ or $`z-k`$ changes the polynomial in each position to $`P(z)+2kU(z)`$ or $`P(z)-2kT(z)`$. In (34) second differences give the interchange relations for the two individual factors. Third differences give commutation of opposite factors in distinct positions. Thus $`S_d(z)=U_d(z)T_d(z)`$. On symmetric tensors the successive shifts in the product $`U_d`$ can be replaced by sums of earlier transpositions. The resulting operators commute in all positions, whence $`U_d(x)U_d(y)=U_d(y)U_d(x)`$.

Adjoin $`d`$ defining factors, replace $`v`$ by $`v+d`$, perform the outward passage, and project to the coefficient with all defining indices zero. Denote the resulting map by $`Z`$. The two summands of a compact root string tensored with the defining representation give the original exchange upon projection. The regularity condition at row $`i`$ is $`u-u_i+1>0`$. A label is visited only once. Consequently a defining index changed to an old label cannot contribute to a later projection. The shifted upper triangle at $`v+d`$ is annihilated by $`Z`$, by moving it through the passage and evaluating the last row. Applied in succession, this equality gives $`ZT_d(y)=R_-\Phi_d`$. Adding the lower triangle gives a split Casimir and a sum of transpositions. The transpositions disappear after subtracting the integral shift. The remaining operator on a highest first-coordinate map gives a new such map whose zeroth component is minus the lowering. Induction gives $`ZU_d(x)=(-1)^d\Phi_d`$. These identities use the inclusion of tensors supported on old labels. The order of the scalar arguments can be reversed between a symmetric input and $`Z`$ by interchanging adjacent arguments.

Choose symmetric tensors $`h,p`$ with $`U_d(x)h=T_d(y)q`$ and $`T_d(x)p=U_d(y)h`$. Both products at $`x`$ are invertible by triangularity. The preceding identities give $`R_-\Phi_d q=(-1)^d\Phi_d h`$. Reversing the old order and interchanging its endpoints gives $`R_+\Phi_d h=(-1)^d\Phi_d p`$. Commutation now gives $`Bp=Cq`$. The remaining exchanges are precisely $`H_{\rm old}`$. This proves the lemma. $`\square`$

**Corollary.** If $`H`$ and $`HP(v+1)`$ are nonnegative on every required old space, then the enlarged opposition form is nonnegative.

**Proof.** On the symmetric weight space put $`P_0=HB`$, $`Q_0=HC`$, $`U_0=\Phi_d^* H_{\rm old}\Phi_d`$ and $`J=\Phi_d^*H_{\rm full}\Phi_d`$. The first three forms are nonnegative by Lemma 7.4, positivity beyond the largest endpoint, and positivity on the old compact group. Since $`B`$ is onto and $`HB`$ is Hermitian, $`\ker P_0=\ker H\subseteq\ker U_0`$. The inclusion follows by equivariance of $`\Phi_d`$. Choose $`D\geq0`$ with $`P_0DP_0=P_0`$ by inversion on the image. The lemma gives $`J=U_0 D Q_0`$. This product is Hermitian, so Lemma 6.3 gives $`J\geq0`$. Products of lowerings span each first-coordinate space. The lowerings commute, so averaging a preimage over all permutations preserves its image. Hence $`\Phi_d`$ is onto the required weight space. $`\square`$

**Lemma (radical implication of Proposition 8.4).** Suppose $`b=u+v`$ is a largest angular value, and $`H`$ and $`HP(v+1)`$ are nonnegative on the old spaces. Place the marked row in any radial position consistent with its radius. Denote by $`J_0`$ the exchanges moving that row to the first position. If $`J_0 z=\Phi_d q`$ and $`HCq=0`$ for a symmetric weight vector $`q`$, then $`H_{\rm full} z=0`$.

**Proof.** Write $`R_-=R_{\rm late}R_{\rm early}`$, where the early labels precede the marked position and the late labels follow it. On symmetric tensors write $`\overline U_d`$ and $`\overline T_d`$ for the triangular products with the order reversed and with the original diagonal parameters. These are the compact adjoints of $`U_d,T_d`$. Indeed taking adjoints reverses the order of the tensor positions. Reversal of the positions followed by permutation of the scalar arguments between symmetric tensors restores the initial order. Taking adjoints also gives the linear interchange relation for each reversed product.

We claim that there is a linear map $`Y`$ satisfying

```math
Y\overline U_d(x)=(-1)^d J_0^*\Phi_d,\qquad
Y\overline T_d(y)=R_{\rm late}^*\Phi_d.
```

Decrease the old upper endpoints by $`p`$ on the early labels and by $`q'`$ on the late labels, increasing the lower endpoints by the same amounts. The angular weights remain fixed. For sufficiently large integral $`p`$ and arbitrary $`q'\geq 0`$, use the projected passage in reverse order followed by $`J_0^*`$ at these parameters. The first identity follows from the lower triangular formula. In the second identity the early exchanges cancel in reverse order on each of the finitely many compact root strings. The second identity also holds on the full weight space with the scalar parameters taken in decreasing order.

For each sufficiently large $`p`$, the map is regular at $`q'=0`$ by the passage denominators. For the other variable, use the second identity on the full weight space. Its right hand side is independent of $`p`$. The diagonal entries to be divided out on early labels are $`v+1+j-v_i-p`$, where $`0\leq j<d`$. Their constant terms are strictly positive since $`v_i\leq v`$. On late labels the entries are independent of $`p`$ and nonzero for every sufficiently large $`q'`$. Successive triangular solution therefore gives regular dependence on $`p`$ at zero, with values in the space of families indexed by sufficiently large $`q'`$. To justify the two specializations, extend evaluation at zero on regular rational sequences to a linear map on the space of all sequences. Such evaluation is well defined since polynomials equal at all sufficiently large integers are equal. Applying the linear extension in $`q'`$ preserves regularity in $`p`$, and on each of the given regular sequences it is the actual value at zero. Specialization in $`p`$ now proves the claim.

Choose $`h`$ such that $`\overline T_d(x)h=\overline U_d(y)Hq`$. This is possible since $`v_i\leq u`$ for every old row. By the passage formula $`R_+^*\Phi_d Hq=(-1)^d\Phi_d h`$. Since $`HC`$ is Hermitian, $`\overline T_d(y)\overline U_d(y)Hq=0`$. Commuting the two products $`\overline T_d`$ and using invertibility at $`x`$ gives $`\overline T_d(y)h=0`$. Thus

```math
R_{\rm late}^*R_+^*H_{\rm old}J_0z=0.
```

The kernel of the displayed product is natural under compact maps and stable under the polynomial action. In fact each adjacent exchange transports the oriented polynomial, $`H_{\rm old}`$ reverses the signs of the old parameters, and the sign of the marked parameter can be changed at the last position. All factors fix the highest weight line of the lowest compact type. The irreducibility argument of Lemma 6.2 therefore places this kernel in the radical of the full form. $`\square`$


## V · Lowering one signed endpoint
<!-- 35–36, 64–72 | Y S P | internal -->

**Lemma.** Let $`A`$ be a positive list of rank $`m\ge1`$, with rows labeled in decreasing order of angular weight $`\gamma`$. In the marked row $`j`$ write the two endpoints in the order $`(r,s)`$, with either orientation allowed. Assume $`\gamma-e_j`$ is dominant, neither endpoint at any $`i<j`$ equals $`s-1`$, and neither endpoint at any $`i>j`$ equals $`s`$. If the defining polynomial of the dual list at $`-s`$ is nonnegative, then the list $`B`$ obtained by replacing $`(r,s)`$ by $`(r,s-1)`$ is positive. This is the case of Proposition 15.6 needed in (49).

**Proof.** For signed endpoints $`(u_i,v_i)`$ let $`\Delta(t)=\prod_i(t-u_i)(t-v_i)`$. Define $`F(t)=\Delta(t)P(t)^{-1}`$ away from the endpoints. Triangular substitution gives a polynomial continuation. At each step, multiply the untouched coordinates by the corresponding diagonal factor and replace the selected coordinate by the numerator in the substitution. The identities $`F(t)P(t)=P(t)F(t)=\Delta(t)I`$ and the intertwining identities extend by continuity.

On the top alternating power, the product of the $`m`$ quadratic factors at $`t,t-1,\ldots,t-m+1`$ acts by $`\Delta(t)`$. Indeed (34) separates the two triangular products and makes each preserve alternation. Evaluate the lower product at the tuple of labels in inducing order. Coefficients at tuples of smaller total position vanish initially and remain zero. In the factor at position $`i`$, numbered from zero, transposition with each earlier position contributes one copy of the given coefficient, since the subsequent factors commute with that transposition. Thus these contributions cancel the displacement $`-i`$. The scalar is $`\prod_i(t-u_i)`$. Reverse the order for the upper product.

Put $`n=m-1`$. For a compact module $`V`$, contraction with the volume tensor identifies $`V\otimes(\mathbb C^m)^*`$ with the alternating subspace of $`(\mathbb C^m)^{\otimes n}\otimes(V\otimes\det^{-1})`$ up to a positive normalization. Write $`J`$ for this map. Apply the preceding determinant identity to the dual list and contract the final defining position. The first $`n`$ factors pass through the contraction. By (80) the final factor at $`t-n`$ gives the dual quadratic at $`-t`$. Consequently the complementary exterior product at $`-s`$ intertwines with $`F(s)`$ after reversal of labels, first off the endpoints and then by continuity. Lemma 7.4 gives $`H_AF(s)\succeq0`$.

Choose a common signed order starting with $`j`$. Let $`X,Y`$ be the normalized comparison maps of the two lists to these signed orders. In the inverse of the upper triangle the last substitution is at $`j`$. Hence $`XF(s)`$ is supported at $`j`$. On a highest vector $`w`$ of weight $`\gamma`$ in $`\mathbb C^m\otimes L`$, with $`L`$ simple of highest weight $`\gamma-e_j`$, clear the denominators in (36). The greatest-component lemma and the factor at $`j`$ leave just the coefficient

```math
\mu=\prod_{i\lt j}(s-1-u_i)(s-1-v_i)\prod_{i\gt j}(s-u_i)(s-v_i).
```

The endpoint exclusions imply $`\mu\ne0`$. The preceding positivity and the nonzero $`j`$-component give $`\mu>0`$. Normalization on the highest line gives $`XF(s)w=\mu e_j\otimes w_j`$.

Relate $`x`$ of weight $`\gamma`$ to $`v`$ of weight $`\gamma-e_j`$ if $`XF(s)x=\mu e_j\otimes Yv`$. With two auxiliary positions put $`R=(z-s)I+(01)`$, where $`(01)`$ exchanges the positions. Equation (34) gives $`F_0(s)RP_1(z)=P_1(z)RF_0(s)`$. Triangular substitution in the common signed order shows that $`RP_1(z)`$ on the source preserves the relation with $`(z-s)P_B(z)`$ on the target.

Consider the subspace of all $`v`$ admitting a related $`x`$ for which

```math
\langle H_A F(s)y,x\rangle=\mu\langle H_B w,v\rangle
```

for every related pair $`y,w`$. It contains the lowest type by the highest-line computation and the compact Pieri rule. Taking adjoints proves stability under compact maps and the scaled polynomial. Closedness gives stability at $`z=s`$. The generated subspace surjects onto the quotient by the radical, so $`H_B\succeq0`$. $`\square`$

## U · Extreme endpoints and equal angular weights
<!-- 35–39 | S V O | internal -->

**Lemmas 9.1, 9.3, 9.4 and Proposition 9.2.** Moving a maximal upper endpoint outward on a row of maximal angular weight among those attaining it preserves and reflects positivity. Deleting that row preserves positivity. Given a positive remainder, reinsertion of $`(u,v)`$ at this extremum preserves positivity precisely when $`P(v+1)\succeq0`$. If the new angular value is largest, the tests raising the new first coordinate are equivalent to $`E(\mathcal D,v+1)`$ on the remainder. If both lists are positive, a nonnegative polynomial value outside $`(v,u)`$ remains nonnegative. On a single angular block the first tests suffice.

**Proof of the assertions used here.** Apply the single endpoint lemma to the dual list for the outward move, then to the original list for its inverse. After moving the endpoint sufficiently far, apply Proposition 8.4 and Lemma 7.4. For the interval assertion use (50). On a single block apply the residue calculation to obtain (51). For the converse, which is unnecessary here, the paper groups repeated radii into absolute values of $`\rho_d`$, and induces from the corresponding unitary characters.

## Z · Deleting an extreme row
<!-- 39–48 | O S M U | internal -->

**Lemma 10.1.** Suppose that the first compact tests hold and that a first angular row $`(u,v)`$ has largest upper endpoint. After its deletion, the remaining list $`\mathcal D`$ satisfies the first compact tests and $`E(\mathcal D,v+1)`$.

**Proof.** Apply the first-row Gram identity to each auxiliary multiplicity. Its two inequalities give the polynomial inequality and, for $`u>v`$, nonnegativity on the defining tensor product. If $`u=v`$, the factor at $`u+1`$ is surjective on the required weight space. Evaluating the same identity on a preimage gives nonnegativity also in this case. The first auxiliary test equivalence of Section 7 gives the assertion. $`\square`$

**Proposition 10.2.** Order the rows by decreasing angular weight. Among rows of maximal upper endpoint choose a first one, or among rows of minimal lower endpoint choose a last one. Deletion of the chosen row preserves all first compact tests.

**Proof.** Duality sends $`(u,v)`$ to $`(-v,-u)`$ and reverses angular order. It suffices to treat a row $`x=(u,v)`$ of minimal lower endpoint and smallest angular weight among the rows attaining that endpoint. Put $`c=u+v`$, place $`x`$ last among the rows of angular weight $`c`$, and let $`L,R`$ be the intervals to its left and right. Restricting to the two sides of the strict cut after $`x`$ gives the tests on $`L\cup\{x\}`$ and $`R`$. Lemma 10.1 applied to the dual of $`L\cup\{x\}`$ gives the tests on the dual list $`L^\vee`$ and $`E(L^\vee,1-u)`$. Every lower endpoint in $`R`$ is at least $`v+1`$. The singularity criterion of Section 6 and continuation from the left give the auxiliary polynomial inequality on $`R`$ at $`v+1`$. Restriction to the unchanged coordinates settles changes supported on one side. This also settles the case where one interval is empty.

Write $`\gamma`$ for the angular weight after deletion. Consider a dominant change $`\gamma+e_i-e_k`$ with $`i\in L`$ and $`k\in R`$. Denote its simple module by $`U`$. Reinsert $`c`$ and make the same change in the enlarged weight. The resulting weight is dominant by the inequalities $`\gamma_i\ge c>\gamma_k`$ and dominance after deletion. Let $`M`$ be its simple module and fix a highest vector $`w\ne0`$. The matrix units omitting the marked coordinate generate from $`w`$ an isometric copy of $`U`$.

Write $`\lambda=-\gamma_L^{\mathrm{rev}}`$ and $`\mu=\gamma_R`$, and label the left interval in reverse order. Write $`\ell(j)`$ and $`r(l)`$ for the corresponding positions in the enlarged list. Let $`a,b`$ label the changed positions on the two sides. Let $`V,N`$ be the simple modules of highest weights $`\lambda-e_a,\mu-e_b`$. Use the negative transpose of the left action on $`M`$ and the usual right action. The common highest vector gives an equivariant map $`F:V\otimes N\to M`$ whose image contains $`w`$. The raising operators between the three intervals annihilate its image.

Let $`Z=(\mathbb C^{|L|}\otimes V)[\lambda]\otimes(\mathbb C^{|R|}\otimes N)[\mu]`$. For $`u_j\in V[\lambda-e_j]`$ and $`v_l\in N[\mu-e_l]`$ define the direct lowering map $`D:Z\to M`$ by

```math
D((e_j\otimes u_j)\otimes(e_l\otimes v_l))
=E_{r(l),\ell(j)}F(u_j\otimes v_l).
```

The commutator of the two matrix units through the marked position gives this formula as the difference of the two successive lowerings. The two-column comparison of Section 10, in the form described below, gives nonnegativity of the old opposition form on $`\mathrm{im}D`$.

We claim that the embedded space $`U[\gamma]`$ lies in $`\mathrm{im}D`$. The span of all products of the operators $`E_{r(l),\ell(j)}`$ applied to $`F(V\otimes N)`$ is stable under the old matrix units by their commutation relations. It contains $`w`$ and hence the embedded copy of $`U`$. Take pure weight vectors in the two factors. The sum of the negatives of the left diagonal weights starts at $`\sum_j\lambda_j-1`$ and increases by one at every lowering. Orthogonality of distinct diagonal weights leaves exactly one lowering in weight $`\gamma`$. Its two initial weights must be $`\lambda-e_j`$ and $`\mu-e_l`$, so that its value belongs to $`\mathrm{im}D`$. Conversely every value of $`D`$ has weight $`\gamma`$ for the old action. Thus the entire span is contained in $`\mathrm{im}D+M[\gamma]^\perp`$, with $`M[\gamma]`$ taken for the old action. Intersecting with $`M[\gamma]`$ proves the claim. The isometric embedding intertwines opposition, so the required test on $`U[\gamma]`$ follows. $`\square`$

**Comparison of the two lowering maps.** Put $`\rho=(u-v)/2`$ and let $`A,B`$ be the weight Casimirs on the two factors of $`Z`$ at $`-c,c`$, extended to the tensor product. Write $`H_d`$ for the product opposition operator. Here the weight Casimir at $`t`$ is $`tI-\sum_{i,j} E_{ij}\otimes E_{ji}`$ on the defining tensor product, restricted to the specified weight. The first-row Gram identity gives $`A\succeq0`$, and the strict cut gives $`B\succeq I`$ by applying that identity at $`c-1`$. The tests on the two sides give $`H_d\succeq0`$. Let $`m`$ denote the marked position. On a pure tensor as above the two maps defining $`\Phi:Z\oplus Z\to M`$ act by $`E_{m,\ell(j)}E_{r(l),m}`$ and $`E_{r(l),m}E_{m,\ell(j)}`$ on $`F(u_j\otimes v_l)`$, respectively. Put $`d z=(-z,z)`$ and $`e z=(Az,Bz)`$, so $`D=\Phi d`$. If $`H`$ denotes old opposition, the exchange relations on the second column give $`H\Phi e=\Phi eH_d`$. In particular $`\Phi e(\ker H_d)\subseteq\ker H`$.

Put $`S=A+B`$, $`K=I+e(I,I)`$ and $`G=\Phi^*H\Phi`$. Write $`D_0,E_0`$ for the upper and lower triangular operators of (56), respectively, so that $`D_0-E_0=K`$. Put $`P=(\rho I+E_0)(\rho I-D_0)`$. The relations $`Kd=d`$ and $`Ke=e(S+I)`$, together with $`S\succeq I`$, show that $`(d,e)`$ is invertible and $`K`$ is nonsingular. The marked Casimir identities make $`GK`$ Hermitian. The enlarged first test and (56) give

```math
G(T+2\rho I)^{-1}T\succeq0,\qquad T=K^{-1}P .
```

For each remaining index $`j`$ set $`h_j=1+|\gamma_j-c|/2`$. Minimality of $`v`$ gives $`\nu_j-h_j<\rho`$. Since the right interval is nonempty, its endpoint inequalities imply $`\rho\ge1`$. For every $`s\ge0`$ the factors in

```math
P+(2\rho+s)(K+sI)=((\rho+s)I-E_0)((\rho+s)I+D_0)
```

are invertible by triangularity. Lemma 10.3 therefore gives $`G_1P\succeq0`$ for $`G_1=GK^{-1}`$.

Write $`Pd=dM_0+eY`$. Let $`P_L,P_R`$ be the two auxiliary polynomials at $`1-u,v+1`$ on the respective factors of $`Z`$. The triangular identities of (60) yield

```math
SY M_0=N_0Y,\qquad N_0=P_LB+P_RA+(2\rho-1)AB .
```

The three summands of $`H_dN_0`$ are nonnegative tensor products. Since $`d^*G_1e=0`$ by $`K`$-symmetry and invertibility of $`S`$, the compression $`Q=d^*Gd`$ satisfies $`QM_0=d^*G_1Pd\succeq0`$.

The radial triangular relations exclude a nonzero covector $`f`$ satisfying $`fK=f`$ and $`fP=\xi f`$ for any $`\xi\in\mathbb C`$ by the first and last nonzero components in radial order. If $`QM_0z=0`$, positivity gives $`G_1Pdz=0`$, so the covector represented by $`G_1dz`$ would have these properties with $`\xi=0`$ unless it vanishes. Thus $`\ker(QM_0)\subseteq\ker Q`$. Put $`J=H_dSY`$. The identity for $`SY M_0`$ and $`H_dN_0=N_0^*H_d`$ imply that $`\ker J`$ is $`M_0`$-stable. For $`z\in\ker J`$ one has $`H_dYz=0`$ and hence $`G_1eYz=0`$. The covectors represented by $`G_1d(\ker J)`$ consequently form a $`P^t`$-stable subspace fixed by $`K^t`$. The same exclusion gives $`\ker J\subseteq\ker Q`$.

Finally $`J(M_0+sI)z=0`$ for $`s>0`$ implies $`H_d(N_0+sS)Yz=0`$. Positivity of both summands gives $`Jz=0`$. Thus $`M_0+sI`$ is invertible modulo $`\ker J`$, and $`Q+tQM_0`$ has image containing $`\mathrm{im}(QM_0)`$ for every $`t>0`$. Since $`\ker(QM_0)\subseteq\ker Q`$, the pencil is nonsingular modulo $`\ker(QM_0)`$ for $`t>0`$ and positive there for large $`t`$. Continuity gives $`Q\succeq0`$ at $`t=0`$. This is the required inequality on $`\mathrm{im}D`$. $`\square`$

## W · Equal entries and a lower endpoint
<!-- 48–57 | O S Y | internal -->

**Lemmas 11.1–11.3, Lemmas 12.1, 12.3, 12.4 and Proposition 12.2.** Suppose the first tests and $`E(\mathcal D,a)`$ hold. For $`g`$ initial signed rows $`(a+i-1,b-a-i+1)`$ the remaining opposition form $`H`$ satisfies $`HP(a+g)\succeq0`$ on the first auxiliary multiplicities. When $`t=a+g`$, $`2t>b+1`$, all remaining endpoints of the first block are below $`t`$, and the strict tail has the tests and is invertible on the auxiliary multiplicities for $`s>t`$, the remaining tests follow. For a single first row $`(u,v)`$, assuming the tests on both lists, $`E`$ descends without change below $`v`$ and with a shift by one at $`v`$. For positive lists, $`P_{\rm old}(v+1)\succeq0`$ gives $`P_{\rm new}(v)\succeq0`$.

**Proof.** The moment identity (68) and cyclicity recover the signs on the full remaining multiplicities. Compression of (69) and the signs of the residues give the converse assertion. The scalar resolvent of the first block gives (77), including the evenness condition at equality.

For Proposition 12.2, put $`m=u-v`$, $`y=v+1`$ and $`d=\ell-u-v`$, where $`\ell`$ is the maximal first coordinate. If $`d<0`$, only the first component can occur and the quadratic at $`v`$ annihilates it. Otherwise let $`R`$ be the sum of the identity and the $`d`$ exchanges of the extra defining factor with the original factors. On tensors symmetric in the latter, $`R^2=(d+1)R`$. Put $`Z=I-R/(d+1)`$, let $`S`$ be the ordered product for the original factors at $`y,\ldots,y+d-1`$, and write $`B(t)`$ for the polynomial in the extra factor at $`y+t`$.

The interchange identity (75) follows by cancelling the scalar product of the numerical factors off its finite zero set and extending by continuity. The crossing argument of Lemma 7.4 applied on the quotient by the old radical gives $`SB(-1)Z\succeq0`$ for the old form. On the fully symmetric part, $`SB(d)R`$ is the product in degree $`d+1`$ applied to $`R`$. The difference of the two quadratic values gives

```math
T=N-mR=B(-1)Z+B(d)R/(d+1).
```

Consequently $`Q=ST`$ and $`QR`$ are nonnegative for the old form. For $`s>0`$, the sum of the three nonnegative terms in the square of $`Q(N+sI)=QT+mQR+sQ`$ shows that $`\ker Q(N+sI)\subseteq\ker Q`$. All kernels here are taken modulo the old radical.

The two lowerings of (76) add to the action of $`(\ell+1)I-\Omega`$ on the old components. Its quadratic form is the sum of the squared norms of the one-step lowering and the original vector. Thus it is invertible and its inverse preserves the shorter kernel by equivariance. Equation (73) and Proposition 8.4 now show that the return to radial order annihilates the polynomial image of $`\ker Q`$. By finite dimensionality $`N+sI`$ is surjective modulo $`\ker Q`$. The old components lift to the symmetric power, and the first component is killed by the quadratic. Hence the translated polynomial is surjective, and therefore injective, on the image of the return map. Since the kernel of the composed passage lies in the longer radical, the longer polynomial has no negative eigenvalue on the positive quotient. This proves the assertion. $`\square`$

## H · A counterexample of least length
<!-- 58–60 | U W Z | internal -->

**Lemmas 13.1, 13.2 and Proposition 13.3.** If the tests fail to imply positivity, choose a counterexample of least length $`m`$ over both lattices. One can arrange its rows as $`(U,a-1),\mathcal D,(w,V_*)`$ with $`U`$ arbitrarily large and $`V_*`$ arbitrarily negative, $`n=|\mathcal D|=m-2>0`$, and $`w>a`$. The middle and both one-sided lists are positive and $`P_{\mathcal D}(a),Q_{\mathcal D}(1-w)\succeq0`$. On $`\mathcal D^+=(\mathcal D,(w,V_*))`$ one has $`E(\mathcal D^+,a)`$ but $`P_{\mathcal D^+}(a)\not\succeq0`$.

**Proof.** Adjoining a sufficiently large first row to any positive list of length at most $`m-2`$ proves $`E\Rightarrow P\succeq0`$ there by minimality. Induct on length to delete the largest radius in the first block of a shorter positive list. Proposition 10.2 and reinsertion then force the extreme rows into distinct end blocks. Use Lemma 9.1 in both directions and the strict-cut restrictions. $`\square`$

## B2 · The mixed form
<!-- 60–64 | H Y O | internal -->

Let $`e_i`$ on $`F_0\otimes A_1\otimes\cdots\otimes A_r`$ contract factors $`0,i`$ and then insert the identity tensor in these positions. Here the symbol $`e_i`$ denotes an operator, distinct from the coordinate vector in Theorem 1.1. Put $`h=n+a-w`$.

**Proposition 14.1 and Lemma 14.2.** In the situation of Section 13, $`0<h<n`$ and $`H_1=P_1(a)(hI-e_1)Q_0(1-w)`$ is not positive semidefinite.

**Equations (80) and (81).** The dual polynomial is $`Q(z)=P(1-n-z)^{t_0}`$, with transpose in the auxiliary factor. Transposing (34) gives the mixed identity (81). Both identities hold before dividing by the radical, including singular inducing parameters.

**Last-row implication used in Section 18.** Suppose $`y=(w,V_*)`$ is strictly last in angular order and strictly first in radius, with $`V_*`$ smaller than every lower endpoint of $`\mathcal D`$ and $`V_*<a`$. Assume $`\mathcal D`$ and $`\mathcal D^+=\mathcal D\cup\{y\}`$ are positive and $`P_{\mathcal D}(a), Q_{\mathcal D}(1-w)\succeq0`$. If $`h>0`$ and the mixed form is positive semidefinite, then $`P_{\mathcal D^+}(a)\succeq0`$.

**Proof.** Work with the dual list of length $`n`$, and write $`H`$ for its opposition operator. Adjoin $`x=(-V_*,-w)`$ at the front. Put $`t=1-w`$, $`v=a-V_*>0`$ and $`T=-V_*-w`$. By reflection it suffices to prove the sign of the enlarged dual polynomial at $`a`$. Let $`M`$ be a simple compact representation of highest weight $`(b,\delta)`$ and let $`L`$ be the simple module of the old rank and highest weight $`\delta`$. Let $`\phi_j`$ denote the lowering map of Section 8 from $`j`$ defining factors tensored with $`L`$. All spaces below are taken at the prescribed angular weight.

If $`b<T`$, the weight space in the tensor product with the dual defining representation vanishes. If $`b=T`$, the zeroth coordinate vanishes. The old coordinates come from the highest face, and the enlarged operator acts by the old dual polynomial there. A positive shift of the latter is surjective modulo the radical, by the assumed sign. Proposition 8.4 in degree zero carries this radical into the enlarged radical.

Otherwise put $`m=b-T=d+1`$ and $`k=h+d`$. Write $`U`$ for the symmetric power of degree $`d`$ tensored with $`L`$ and $`V`$ for that of degree $`m`$ tensored with the dual defining representation and $`L`$. Use $`S_j=P_1(t)\cdots P_j(t+j-1)`$ on the corresponding space. Denote the dual polynomial at $`a`$ on $`V`$ by $`R`$. Let $`c`$ contract the first defining factor against the dual. Set $`C=mc`$ and let $`Y`$ be insertion of the identity tensor followed by orthogonal symmetrization. Then $`Y^*=c`$, $`CY=(n+d)I`$ and $`YC=\sum_i e_i`$ on $`V`$, by contraction of the individual summands.

Apply Lemma 7.4 with metric $`HR`$ and factors $`((h+s)I-e_i)P_i(t+s)`$. Equation (81) gives self-adjointness and the mixed hypothesis gives the sign at $`s=0`$. The exchange relation follows from $`e_i e_j=e_i(ij)`$ for $`i\ne j`$ and commutation of $`e_i`$ with $`P_j`$ for distinct positions. Since $`e_i^2=ne_i`$, the new factors are invertible between consecutive integral parameters. On symmetric tensors their ordered product equals

```math
\left(\prod_{j=0}^{d-1}(h+j)\right)(kI-YC)S_m.
```

Indeed, multiplying successively from the last position removes one scalar at each step by $`e_i e_j q=e_iq`$ for symmetric $`q`$. Taking adjoints gives

```math
\mathrm{Re}\langle HS_m(kI-YC)Rq,q\rangle\ge0 .
```

Let $`\Omega`$ be the split Casimir of the first defining position with the remaining defining positions and $`L`$. Put $`X=mc(bI-\Omega)`$, with the dual position left unchanged, and $`D_0=X-vC`$. Define $`G=CP_1(t+d)`$. Moving the last position to the front and contracting gives $`CS_m=S_dG`$. By (80), $`cR=cP_1(1-n-a)`$. Subtraction of the two quadratics gives $`G=kD_0+CR`$, since the dual factor contributes $`-nc`$ to the contracted split Casimir. Thus

```math
\mathrm{Re}\langle HS_mYGq,q\rangle
=m^{-1}\mathrm{Re}\langle HS_dGq,Gq\rangle\ge0 .
```

The lowering map on $`U\oplus V`$ sends $`(p,q)`$ to the sum of the insertion of $`\phi_d(p)`$ in coordinate zero and the lowering of $`q`$ from the old dual coordinates. The latter has zeroth coordinate $`-\phi_d(Cq)`$, by the dual action. The map is onto by lifting the old coordinates and then the zeroth one. Under this map the enlarged polynomial acts by

```math
(p,q)\longmapsto (kvp+Gq,\ vYp+YD_0q+Rq).
```

For $`s>0`$ add $`sI`$ and solve the first equation exactly. After multiplication by $`k(kv+s)`$ the second operator is

```math
(kv+s)(kI-YC)R+sYG+k(kv+s)sI.
```

The two estimates imply that any vector mapped into $`\ker(HS_m)`$ belongs to $`\ker(HS_m)`$. Finite dimension gives surjectivity modulo this radical. Proposition 8.4 applied to the dual highest face sends it into the enlarged radical. Consequently every positive shift of the enlarged polynomial is surjective on the quotient by the radical. Self-adjointness excludes all negative eigenvalues. This proves the assertion. $`\square`$

## B3 · Partial traces and reinsertion
<!-- 73–77 | V M P | internal -->

For $`1\leq r<h`$ let

```math
H_r=L_r(a)\left((h-r+1)I-\sum_{i=1}^r e_i\right)Q_0(1-w).
```

**Lemma 16.1, Proposition 16.2 and Corollary 16.3.** For a positive list with $`P(a),Q(1-w)\succeq0`$, use the number $`r`$ of unused rows in the chain. If $`1\leq r<h`$, then $`H_r\succeq0`$ implies $`H_1\succeq0`$. Starting a chain at $`t>w`$ with $`P(t)\succeq0`$ preserves positivity of the list and the sign of $`Q(1-w)`$.

**Lemma 17.1.** For two positive lists related by adjoining $`(a+i,b-a-i+1)`$ for $`1\leq i\leq g`$, $`g\geq1`$, the sign $`Q(1-w)\succeq0`$ passes to the enlargement if $`(b+1-a-w)(a+g+1-w)\geq0`$.

**Alternative argument in the paper.** Equation (100) identifies the pullback of the shifted dual polynomial with $`H_r/(h-r)`$. Compute the image of the partial trace of $`L_r`$ and bound the partial transpose by (103). Lemma 6.3 compares the resulting compressions. 

**Proof of Lemma 17.1.** Use the signed order $`(a-b+i,-a-1-i)`$ for $`0\le i<g`$, followed by the old rows. The first $`g`$ angular entries equal $`-b-1`$. The normalized exchanges preserve the highest weight equations on these entries for vectors generated from the lowest type. Equality of the weights and the adjoint matrix unit relations give both root equations for every pair in the block. Consequently the two scalar factors at $`z=1-w`$ are $`\alpha=z-a+b`$ and $`\beta=z+a+g`$. On the two summands the polynomial is

```math
(p,q)\longmapsto \big(\alpha(\beta p-Rq),P_{\rm old}q-R^*(\beta p-Rq)\big),
```

where the adjoints are for the old opposition form. Its radical is preserved by the two equations. After a positive shift $`s`$, elimination of $`p`$ gives

```math
(\alpha\beta+s)(P_{\rm old}+sI)q+sR^*R q=0
```

on the old quotient. Pairing with $`q`$ gives $`q=0`$ and hence $`p=0`$. The kernel of the comparison on the generated subspace is stable under the polynomial entries and meets the lowest type trivially. Lemma 6.2 therefore places this kernel in the radical for the full list. Thus no negative eigenvalue survives in the full quotient. $`\square`$

## B4 · Direct comparison in degree one
<!-- 60–61, 76–80 | B2 B3 | internal -->

**Lemma.** Suppose $`\mathcal D`$ is obtained from $`\mathcal R`$ by adjoining the $`g`$ rows $`\{a+i,b-a-i\}`$ for $`0\le i<g`$. Assume

```math
a+w-1\le b,\qquad w\lt a+g,\qquad P_{\mathcal D}(a)\succeq0,\qquad
\mathcal R\text{ positive},\qquad Q_{\mathcal R}(1-w)\succeq0.
```

Then the mixed form $`H_1`$ of (83) is positive semidefinite. This suffices for the last contradiction of Section 18.

**Proof.** Put $`n=|\mathcal R|`$, $`m=n+g`$, $`z=1-w`$, $`\alpha=z-a+b`$, $`\beta=a+g-w`$ and $`h=m+a-w`$. Thus $`\alpha\ge0`$ and $`h-n=\beta>0`$. Work in the compact realization of the dual of $`\mathcal D`$. Denote its opposition operator by $`H`$, its defining polynomial at $`z`$ by $`P`$, and its contragredient polynomial at $`a`$ by $`Q`$. Write $`e`$ for contraction followed by insertion and $`K=hI-e`$. The mixed form is represented by $`HQKP=HPKQ`$ by (81), with $`HQ\succeq0`$.

Take the first $`g`$ signed pairs to be $`(a-b+i,-a-i)`$, followed by the old dual list. Let $`X`$ be the normalized comparison from the presenting order and let $`J=H_{\rm old}X`$, with the old opposition acting on all restricted compact factors. On vectors generated from the lowest type, $`\ker J\subseteq\ker H`$ by the same determinant equations and stability argument as in Lemma 17.1. The partial transpose identity (80) makes $`Q`$ preserve this generated space and intertwine with $`X`$.

Let $`v`$ be a generated vector and put $`x=XQv`$. In the contragredient factor $`x`$ has no index in the first block. Indeed the lower triangle at $`a`$ contributes $`a-a-i+i=0`$ on these indices, by the determinant equations after the upper triangle. Write $`x=(p,q)`$ according to the first and second blocks of the defining factor. Write $`C`$ for contraction over the last $`n`$ coordinates, $`Y`$ for insertion there and $`Y_g`$ for insertion over the first $`g`$ coordinates. Put $`W=hI-YC`$. Since $`CY=nI`$, one has $`CW=\beta C`$ and $`W\succeq\beta I`$ for the old form. Now
$` Kx=(hp-Y_g Cq,Wq). `$
In the upper-right rectangular operator the dual factor contributes $`-Y_g C`$. Let $`R`$ denote the operator without this contribution and let $`T`$ be the lower-left operator with the minus sign removed. The first component after the upper triangle is
$` \beta(hp-Y_g Cq)-(R-Y_g C)Wq=\beta hp-RWq. `$
The two components after applying both triangles are therefore
$`\big(\alpha(\beta hp-RWq),\ P_{\rm old}Wq-T(\beta hp-RWq)\big).`$
On the old quotient $`\langle TRWq,Wq\rangle=\|RWq\|^2`$, since $`RWq`$ has no dual index in the first block and is orthogonal to $`\mathrm{im}Y_g`$.

Suppose $`s>0`$ and $`JQ(KP+sI)v=0`$. By (81), elimination of $`p`$ in the preceding formula gives
$` (\alpha\beta h+s)(P_{\rm old}Wq+s q)+sTRWq=0 `$
modulo the old radical. Pair with $`Wq`$. The three terms have nonnegative real part and the middle term bounds $`(\alpha\beta h+s)s\beta\|q\|^2`$ from below. Hence $`q=0`$ and then $`p=0`$ in the old quotient. Thus $`JQv=0`$ and $`HQv=0`$. In finite dimension the inclusion $`\ker(JQ(KP+sI))\subseteq\ker(JQ)`$ gives surjectivity of $`JQ(KP+sI)`$ onto $`\mathrm{im}(JQ)`$ on the generated space. This space maps onto the full quotient by $`\ker H`$. Hence $`KP+sI`$ is onto modulo $`\ker(HQ)`$ for all $`s>0`$. Self-adjointness for $`HQ`$ proves the assertion. $`\square`$

## L · Positivity on invariants
<!-- 77–80 | K B4 W | internal -->

**Theorem 18.1.** For every list on either endpoint lattice the first compact tests imply positivity. Equivalently, the opposition form is nonnegative on every angular weight space before passage to the radical quotient. In particular the normalized form is positive definite on every isotypic component fixed by the upper factor $`U(p)`$ in the setting of Section 5, including singular infinitesimal characters.

**Proof.** Use a counterexample of least length. By duality arrange that the first angular value $`b`$ in the middle list is at least $`a+w-1`$. By Proposition 13.3, $`k=b/2-a>0`$ and some radius in that block exceeds $`k`$. Equations (51) and (77) supply distinct rows for $`a,\ldots,b-a+1`$. If $`g`$ rows are selected there, then $`t=a+g>w`$, $`2t>b+1`$, and every endpoint remaining in the first block is below $`t`$. Lemmas 7.1, 7.2 and 11.2–11.3 give the tests after deletion on $`\mathcal D^+`$. Minimality and the dual of Proposition 9.2 yield positivity of the remaining middle list $`\mathcal D_0`$ and $`Q_{\mathcal D_0}(1-w)\succeq0`$. Apply the direct comparison in degree one with $`\mathcal R=\mathcal D_0`$. Its two scalar inequalities are precisely $`b\ge a+w-1`$ and $`t>w`$. This gives $`H_1\succeq0`$, contradicting Proposition 14.1. For the assertion about the upper factor, apply Proposition 5.3 to transfer nonnegativity to the full isotypic component. Its restriction is nondegenerate by irreducibility and compact orthogonality, hence positive definite. $`\square`$

**Shorter route to the strict bound in Proposition 14.1.** Use (77) and the necessary inequalities in (51) before applying the mixed-form argument. The selected rows already give $`n\ge g\ge b-2a+2`$. Since $`b\ge a+w-1`$, this gives $`h=n+a-w\ge1`$. Thus the positive value of $`h`$ used in (87) is available independently of (86). The last-row implication above applies in this strict range.

## X1 · Compact groups and parabolic induction
<!-- 5–9, 19 | | external -->

For a module of real infinitesimal character use the standard submodule with its translated fine type. Comparison of the two chambers on the Levi and finite length of derived induction give the block description. The weight inequalities follow from relative cochains. For Lemma 2.1, Schur–Weyl duality gives the trace generators by writing permutations as products of disjoint cycles. The same argument with vectors and covectors gives the contractions in Lemma 6.2.

## X2 · Oscillator representation and globalization
<!-- 10–14 | | external -->

Assume the Cartan integration formula, the globalization with its continuous invariant form, the commuting polynomial actions with the specified twists and Przebinda’s infinitesimal-character correspondence on simple quotients. The proof establishes convergence in sufficiently large rank, descent of the invariant pairing to the coinvariants and compatibility when two opposite columns are added.

## X3 · Standard intertwining operators
<!-- 20–23 | | external -->

Use normalized induction from limits of discrete series, induction in stages at exponent zero and the decomposition for a singular odd real root. For the unitary principal series at zero, assume that every lowest compact type of each simple constituent is lowest in the induced module. These assertions give generation by the lowest compact types in the closed chamber. The elementary intertwiners, their normalization and the passage to the simple quotient are proved in Lean.

## X4 · Finite-dimensional analysis
<!-- 14, 26–80 | | external -->

The standard results used here include the spectral theorem, Sylvester's law of inertia, continuity of eigenvalues of Hermitian matrices, and ordinary facts on analytic and rational matrix families. In particular constancy of inertia applies to a continuous family of nonsingular Hermitian matrices on a connected interval. The proof of Proposition 10.2 uses the comparison on the two lowering maps in place of Lemma 10.5.
