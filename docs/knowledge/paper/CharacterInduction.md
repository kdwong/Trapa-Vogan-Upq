# Hypotheses for Theorem 1.3

The [catalogue of assumptions](admissions.md) separates the cited results from the additional hypotheses in each application. See also the [logical dependence of the principal results](dependence.md).

[Theorem 1.3](../../../lean/Upq/Aq/Main.lean) concerns an arbitrary irreducible Harish–Chandra module $`X`$ of $`U(p,q)`$. Its only additional hypothesis is shifted integrality of the infinitesimal character. In particular, the statement imposes no positivity, regularity, preferred lowest type, or choice of induction parameters on $`X`$.

The [Lean dependency report](../../../lean/verification/dependencies.txt) records the exact axioms used by each result. In addition to the [classical inputs shared with Theorem 1.1](Assumptions.md), the proof uses the declarations below. These declarations are hypotheses. The references identify the classical results and the identifications of conventions included in the hypotheses. Several declarations collect multiple inputs.

## Dependence on the project axioms

All eight formulations of [Theorem 1.3](../../../lean/Upq/Aq/Main.lean#L54) have the same 31 project axioms in the [Lean report](../../../lean/verification/dependencies.txt). This count excludes `propext`, `Classical.choice` and `Quot.sound`. The following 19 are among the [25 inputs to Theorem 1.1](Assumptions.md).

| Namespace | Declarations shared by both proofs |
| --- | --- |
| `Upq.Angular.Space.External` | `complete`, `dominance`, `highestCopy`, `highestLine`, `permutation`, `pieri`, `simple` |
| `Upq.External` | `cartanProduct`, `compactResolution`, `flag`, `compactModel`, `hcDifferential`, `highestHom`, `integrateLower`, `lowerCopy`, `blockLowestInQuotient`, `standardPair`, `temperedBlocks`, `contractionGenerators` |

The other 12 are specified below. [Corollary 1.4](../../../lean/Upq.lean) uses the union of the two sets of inputs, hence 37 project axioms. For example, the oscillator hypothesis is used by Theorem 1.1 and the corollary. The proof of Theorem 1.3 is independent of it. The two proofs share [Theorem 18.1 for lists](../../../lean/Upq/ListCriterion.lean#L9). The [row deletion in the proof of Theorem 1.3](../../../lean/Upq/Aq/LeadingSign.lean#L15) uses this result independently of Theorem 1.1.

The [full multiplicity statement of Lemma 30.1](../../../lean/Upq/Aq/StableMultiplicity.lean#L141) also uses `Upq.External.tensorWeyl` to identify the multiplicity when the two exterior partitions are zero. The deduction of Theorem 1.3 needs only the two [occurrences](../../../lean/Upq/Aq/Reduction.lean#L24), proved directly from the pairing. The [recovery of the original module](../../../lean/Upq/Aq/Recovery.lean#L52) uses only `standardPair`, `classification`, `trapa`, `separatedPartition` and `langlands`.

## Normalization

Let $`\mathfrak q=\mathfrak l+\mathfrak u`$ be a $`\theta`$-stable parabolic, $`K_L`$ its compact Levi subgroup, $`\mathfrak n=\mathfrak u\cap\mathfrak k`$, $`\mathfrak v=\mathfrak u\cap\mathfrak p`$ and $`S=\dim\mathfrak n`$. The [normalized right functor](../../../lean/Upq/Aq/Induction.lean) is FPP’s [RelativeNormalizedInductionData.rightInductionFunctor](../../../lean/vendor/FPP/ClassicalFPP/SectionFourRelativeNormalizedInduction.lean#L99). It is the right derived Zuckerman functor applied to the $`K_L`$-finite coinduction of $`Z\otimes\det\mathfrak u`$. The Euler class is $`\sum_j(-1)^{j-S}[\mathcal R_{\mathfrak q}^j Z]`$. The identification of conventions with statements using the dual left functor is included in the inputs, following §21.2 of the manuscript.

Write $`n_i=r_i+s_i`$ for the size of block $`i`$ and $`e_i`$ for its determinant exponent. In the ambient group of size $`N=p+q`$, the integer recorded for an infinitesimal character entry $`\lambda`$ is $`\lambda+(N-1)/2`$. The lowest label of the $`i`$th string is $`e_i+\sum_{j>i}n_j`$. FPP numbers the blocks for its real parameters by increasing content. The ordered character presentation places the larger shifted centers first. The two conventions are related through the indicated block orders.

## Ranges and induction in stages

The names in this section belong to `Upq.Aq.External`.

| Lean declaration | Assumed result and scope |
| --- | --- |
| [weaklyFair](../../../lean/Upq/Aq/WeaklyFair.lean#L126) | Knapp–Vogan, Theorems 0.53(b) and 0.54. For a $`\theta`$-stable parabolic and a unitary determinant line satisfying the weakly fair root inequalities, the normalized middle degree is unitarizable. Nonvanishing and irreducibility are not assumed. |
| [trapa](../../../lean/Upq/Aq/Transitivity.lean#L89) | Trapa, Definition 3.4, Lemma 3.5(c), Theorem 3.1(b)(i),(iv) for left induction and Knapp–Vogan, Proposition 0.43(b) and Theorem 0.44(b), for Hermitian duality. In the mediocre range for a determinant line the other degrees vanish. A nonzero middle degree is an irreducible Harish–Chandra module. No implication from unitarity to the existence of a presentation is included. |
| [good_range](../../../lean/Upq/Aq/RangeTheorems.lean#L21) | Knapp–Vogan, Theorems 0.46(b), 0.50(a),(b),(c′) and 0.51(b), with the reverse block order and determinant twist of entry 30. For irreducible Harish–Chandra coefficients with the stated central character and strict inequalities, cohomology is concentrated, the middle degree is irreducible and Harish–Chandra, and unitarizability passes to it. |
| [inductionInStages](../../../lean/Upq/Aq/Transitivity.lean#L104) | [Vogan, Proposition 6.3.6, pp. 351–353](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=187), for right induction. For compatible nested parabolics and concentrated inner induction the spectral sequence gives the middle degree isomorphism. No concentration hypothesis on the outer induction is used. |

The [construction of the parabolic](../../../lean/Upq/Aq/Parabolic.lean), [degree](../../../lean/Upq/Aq/RootCount.lean), [determinant lines](../../../lean/Upq/Aq/InducingLine.lean), [unitarity](../../../lean/Upq/Aq/UnitaryLine.lean), [arbitrary character classification](../../../lean/Upq/Aq/ArbitraryCharacter.lean), [root inequalities](../../../lean/Upq/Aq/WeaklyFair.lean) and [central character](../../../lean/Upq/Aq/LineEntries.lean) are proved. The [mediocre inequalities](../../../lean/Upq/Aq/Transitivity.lean), [compatibility under refinement](../../../lean/Upq/Aq/ConsecutiveStage.lean), [compact case](../../../lean/Upq/Aq/CompactBorel.lean) and [good range for the lower enlargement](../../../lean/Upq/Aq/MiddleGood.lean) are also proved.

## Real infinitesimal character and the designated constituent

These four inputs use Wong–Zhang, §§2.1–2.3, and the real Langlands classification. They are used for $`U(p,q)`$ at the general ranks of those sections. No classification of the unitary dual in rank two is used. The block labels include the lowest type and the actual subquotient of the induction defined by the [Classical FPP block coordinates](../../../lean/vendor/FPP/ClassicalFPP/UnitaryBlockInduction.lean#L235).

| Lean declaration | Assumed result and scope |
| --- | --- |
| [classification](../../../lean/Upq/Aq/BlockWitness.lean#L76) | Wong–Zhang, Definitions 2.1–2.2 and 2.5, Theorem 2.3 for the tempered data, §2.2, Method I and the paragraph before Example 2.6 for the general parameters. A simple Harish–Chandra module of real infinitesimal character admits a valid block datum. It has the associated lowest type, the prescribed infinitesimal character up to permutation and the indicated realization as a constituent. |
| [methodII](../../../lean/Upq/Aq/LargeFlag.lean#L21) | Wong–Zhang, §2.2, Method II. With no parallelograms, all lower slots paired and the residual upper compact string prescribed, the module occurs as a subquotient of the normalized real induction with the corresponding characters. |
| [langlands](../../../lean/Upq/Aq/RestoreLabels.lean#L67) | Langlands uniqueness ([Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=32)) with the block convention of Wong–Zhang, Theorem 2.3 and §2.2, Method II. [Wong, end of Example 4.9](https://arxiv.org/pdf/2210.08684#page=14) supplies the precise orientation rule. See [Lemma 10](Justification.md#the-block-labels) for the equivalence with the two multisets. For two designated simple modules, isomorphism is equivalent to equality of the multisets of positive parameters and of residual tempered blocks. A positive exponent $`\nu`$ at content $`\gamma`$ is recorded by $`(2\gamma,\nu)`$, representing the complex character with parameters $`(2\gamma,2\nu)`$. Each positive exponent removes one position from each compact row of its block. Empty blocks are omitted. The orientation of a surviving parallelogram is retained. |
| [separatedPartition](../../../lean/Upq/Aq/Recovery.lean#L25) | [Salamanca-Riba–Vogan, Theorem 2.13(a)–(b)](https://math.mit.edu/~dav/unitAMrev.pdf#page=18). The cited theorem concerns left induction. Under the specified coordinate gaps and irreducibility of the enlarged module, we assume the full restored labels occur on a simple subquotient of normalized right induction. The [shift calculation](dependence.md#the-shift-in-entry-35) explains the convention. [Lemma 11](Justification.md#the-block-labels) derives both label assertions using Knapp–Vogan, Theorem 0.50, and Vogan, Proposition 6.3.6. |

The proof deduces the [size and parity conditions](../../../lean/Upq/Aq/BlockWitness.lean), [exhaustion of the unpaired entries](../../../lean/Upq/Aq/Saturation.lean), [prescribed lowest type](../../../lean/Upq/Aq/GeneratedQuotient.lean) and [passage from subquotient to quotient](../../../lean/Upq/Aq/GeneratedQuotient.lean). For recovery it computes the [two determinant parameters, restored shifts and separation inequalities](../../../lean/Upq/Aq/RestoreLabels.lean). Irreducibility identifies the selected subquotient with the entire enlarged module. Cancellation of the common exterior parameters then [recovers the original module](../../../lean/Upq/Aq/Recovery.lean) at one sufficiently large exponent.

## Compact multiplicities and finite-dimensional tensor products

For a compact type $`F_\xi`$ put $`B=Z\otimes\det\mathfrak v\otimes\mathrm{Sym}(\mathfrak v)`$. Write $`\Lambda_-(D)=\sum_i(-1)^i\bigwedge^i D`$. The centered compact Euler pairing is

$$
\sum_j(-1)^{j-S}[\mathcal R_{\mathfrak q}^j Z:F_\xi]
=\left\langle F_\xi|_{K_L}\otimes\Lambda_-(\mathfrak n^*),B\right\rangle_{K_L}.
$$

Here the bracket pairs a finite virtual character with the compact multiplicities of $`B`$. The symmetric degrees contributing to a fixed test are bounded for finite-dimensional inducing data, and likewise for the exterior determinant factors with a fixed middle module. The latter case uses the grading scalar with block values $`(1,0,-1)`$. For the compact pairing below the proof supplies concentration and proves [finiteness of the partition sum](../../../lean/Upq/Aq/CompactEuler.lean#L340). The compact trace in entry 38 uses the full Euler class.

| Lean declaration | Assumed result and scope |
| --- | --- |
| [blattnerCauchy](../../../lean/Upq/Aq/CompactEuler.lean#L437) | [Vogan, Theorem 6.3.12, pp. 357–358](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-green-book.pdf#page=190), with compact Cauchy decomposition and tensor adjunction in the specified conventions for a finite family of mixed rectangles. At most one compact block carries an arbitrary Harish–Chandra factor. Only that block may have a compact row shared by the rectangles. |
| [cohomologicalEuler](../../../lean/Upq/Aq/LeviTensor.lean#L478) | The additive Euler operation on regular Levi numerators, its realization by finite-dimensional coefficients, its values at lines, its infinitesimal character and the finite tensor filtration on the inducing side. |
| [compactCharacter](../../../lean/Upq/Aq/CompactTests.lean#L118) | The generalized Blattner formula with the finite Weyl characters of the compact test and Levi coefficient, as a stabilized finite constant term. |
| [principalCharacter](../../../lean/Upq/Aq/CompactTests.lean#L123) | Normalized real induction, its infinitesimal character, composition factors at trivial residual weight, compact Frobenius reciprocity and tensoring on the inducing torus. |

[Lemma 12 and the Euler construction](Justification.md#euler-classes-and-finite-characters) give the character formulas for compatible choices.

The first name is in `Upq.Aq.External` and the last three in `Upq.Aq.Pf.External`. The [catalogue, entries 36–38](admissions.md#euler-classes-and-tensor-identities), records precisely which identifications are additional assumptions. The [derived projection formula](../../../lean/Upq/Aq/LeviTensor.lean#L229) follows from the FPP theorem. The [exterior expansion](../../../lean/Upq/Aq/LeviTensor.lean#L43), [singular cancellation](../../../lean/Upq/Aq/LeviTensor.lean#L70) and [residual dominance condition](../../../lean/Upq/Aq/RealEuler.lean#L72) are proved. The same tensor operation is used by [specialization](../../../lean/Upq/Aq/CompactTests.lean#L126). The [filtration argument](../../../lean/Upq/Aq/LeviTensor.lean#L326) deduces the tensor identity from short exact sequences before projection. The [finite constant term](../../../lean/Upq/Aq/EulerTrace.lean#L614) is evaluated by [circle averages](../../../lean/Upq/Aq/EulerTrace.lean#L620) and [passage to the limit](../../../lean/Upq/Aq/EulerTrace.lean#L574). For lower slots in block order take radii $`1,\ldots,q`$. For an upper slot use $`d+1/2`$ when there are $`d`$ lower slots in strictly earlier blocks. Every noncompact nilradical root has modulus less than one in these coordinates. The integral is multiplied by the order of the compact Levi Weyl group in the unnormalized formula.

The two specializations of the compact pairing are proved. For [two consecutive columns](../../../lean/Upq/Aq/SignedEuler.lean#L377) the compact factors of the rectangles are disjoint. Lean derives both row formulas and counts their solutions as pairs of partitions. For the [lower enlargement](../../../lean/Upq/Aq/FramePairing.lean) the two rectangles share the middle upper factor. The determinant weights give $`M+p`$ and $`-M-p`$ on the outer factors and zero on the middle factor. The proof identifies the dual Schur factors on the middle block, recovers the unique partitions from the exterior labels and treats zero contributions as well.

The proof gives the [compact alternation (115)](../../../lean/Upq/Aq/Blattner.lean), its [two-block specialization](../../../lean/Upq/Aq/SignedEuler.lean), the [middle tensor multiplicities](../../../lean/Upq/Aq/MatrixEuler.lean) and [Lemma 30.1](../../../lean/Upq/Aq/StableMultiplicity.lean). For §23 it carries out [central projection](../../../lean/Upq/Aq/ExteriorTensor.lean), [translation](../../../lean/Upq/Aq/Translation.lean), [the circle calculation](../../../lean/Upq/Aq/RadialTrace.lean), [Weyl cancellation](../../../lean/Upq/Aq/WeylRefinement.lean), the [signed matching identity](../../../lean/Upq/Aq/CompactFormula.lean) and the [least-list criterion](../../../lean/Upq/Aq/CharacterCriterion.lean).

## References

- A. W. Knapp and D. A. Vogan, Jr., *Cohomological Induction and Unitary Representations*, Princeton Mathematical Series 45, 1995.
- R. P. Langlands, *On the classification of irreducible representations of real algebraic groups*, Mathematical Surveys and Monographs 31 (1989), 101–170.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, 1995. The compact calculations use the Cauchy identity and the exterior Pieri rule.
- P. E. Trapa, *Annihilators and associated varieties of $`A_{\mathfrak q}(\lambda)`$ modules for U(p,q)*, Compositio Mathematica 129 (2001), 1–45.
- K. D. Wong and H. Zhang, [*The unitary dual of U(n,2)*](https://doi.org/10.1093/imrn/rnae097), International Mathematics Research Notices 2024, 10678–10707.
