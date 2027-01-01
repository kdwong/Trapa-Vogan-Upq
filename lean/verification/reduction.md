# The proofs of Theorems 1.1 and 1.3 after the change of foundations

This historical comparison ends with [the reference review](https://github.com/kdwong/Trapa-Vogan-Upq/tree/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/verification). All counts and references to the current proofs below refer to that revision. See the [updated catalogue](../../docs/knowledge/paper/admissions.md) and [verification report](README.md).

## Mathematical scope

The [signature criterion](../Upq/Main.lean), the [eight forms of Theorem 1.3](../Upq/Aq/Main.lean) and [Corollary 1.4](../Upq.lean) retain their statements. The [source comparison](../scripts/compare_proofs.py) checks the three concluding files against 26 December after replacing the former notation for the category and the expanded Harish–Chandra predicate.

For an [ambient pair](../Upq/Statement.lean) $`G`$, let $`P`$ denote its algebraic Harish–Chandra pair. FPP's `Representations` is ABPTV's category of $`(\mathfrak g,K)`$-modules for $`P`$. The Lie action and the rational compact action of each object satisfy the ABPTV compatibility conditions. Finite generation and admissibility are imposed by the ABPTV Harish–Chandra predicate. There is one category throughout the proofs.

For a parabolic $`\mathfrak q=\mathfrak l\oplus\mathfrak u`$ with compact Levi subgroup $`K_L`$, put $`S=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)`$. The [character presentation](../Upq/Aq/Induction.lean) uses the FPP object

$$
R^S\Gamma_{K_L}^{K}\left(
\mathrm{Hom}_{U(\mathfrak q)}(U(\mathfrak g),Z\otimes\det\mathfrak u)_{K_L\text{-finite}}
\right).
$$

Here $`Z`$ is inflated from the Levi and $`\det\mathfrak u`$ denotes the top exterior power. [Audit.lean](../Audit.lean) checks the category, the Harish–Chandra predicate and the assertion of isomorphism to this induced object by definitional equality.

## Comparison after review of the external assumptions

The [current measurements](reduction.tsv) include the additional proofs of consequences of the external inputs. The section headed **Historical comparison** and the following discussion of the change of foundations describe [revision 674055e](https://github.com/kdwong/Trapa-Vogan-Upq/tree/674055ee8a15c07fab65c13f99e7730791abafcc). The verification section below refers to the present revision.

| Sources | Project modules | Project lines | Theorem and lemma proof lines | Lines on the fixed paths | Proof lines on the fixed paths |
| --- | ---: | ---: | ---: | ---: | ---: |
| 26 December | 1,140 | 96,782 | 44,553 | 29,155 | 12,296 |
| After the change of foundations, before the reference reviews | 1,143 | 86,716 | 40,395 | 22,442 | 9,472 |
| After the reference reviews | 1,144 | 88,540 | 41,399 | 23,476 | 9,980 |

The reviews added a net 1,824 lines, including 1,004 lines of theorem and lemma proofs. Relative to 26 December the net reduction is 8,242 lines, including 3,154 lines of proofs. The same search on the present sources returns 186 files, 23,780 lines and 10,156 lines of proofs.

## Historical comparison with 26 December

The [selection of 187 paths](selection.txt) remains fixed for the comparison. An absent file contributes zero lines. The two sets of three columns below refer respectively to the entire project and to those 187 paths.

| Sources | All files | Lines | Proof lines | Selected files present | Lines | Proof lines |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 26 December | 1,140 | 96,782 | 44,553 | 186 | 29,155 | 12,296 |
| Including the separate compact and symbol results | 1,143 | 97,149 | 44,807 | 186 | 29,161 | 12,300 |
| Revised proofs | 1,143 | 86,716 | 40,395 | 185 | 22,442 | 9,472 |

* **Net change.** Across the project there are 10,066 fewer lines, including 4,158 fewer lines in theorem and lemma proofs. The respective reductions in the fixed selection are 6,713 and 2,824.
* **Simplification alone.** The second row includes the earlier separately recorded additions. Measured from that row, the reductions are 10,433 lines and 4,412 proof lines overall, and 6,719 lines and 2,828 proof lines in the selection. Non-whitespace characters in proof bodies fell from 1,338,939 to 1,216,981 overall.
* **Whole files mentioning the structures.** Searching `Upq.lean` and `Upq/**/*.lean` afresh for `Representations|GKCoordinates|HarishChandra|[cC]oaction|[iI]nductionFunctor` selects 185 files with 22,504 lines and 9,516 proof lines. On 26 December the same expression selected only 119 files with 19,565 lines because some names differed. The fixed paths avoid this change in membership.
* **The earlier count of 28,683 lines.** The [two archived selections](areas.tsv) give 28,677 lines with the earlier shared declarations and 26,310 after the subsequent revisions. For three files the earliest available copies in these two selections already include changes made after the [declaration list of 29 December at 17:09](selection29.tsv). The final declarations of `BlockPoints.lean`, `Parabolic.lean` and `CompactPairing.lean` began respectively at lines 85, 141 and 100 in that list and at lines 81, 135 and 104 in the archive. Their proof or definition lengths agree. Assuming the same number of lines from each final declaration to the end of its file, the three corrections give $`28\,677+4+6-4=28\,683`$ lines. This reconstructs the reported count. All comparisons with 26 December use the archived sources directly.

In the fixed selection `BlockPoints.lean` was added after 26 December. `CharacterEquivalence.lean` and `PBWProjection.lean` have been superseded by FPP results. `StablePair.lean` and `UnitBrackets.lean` remain in the comparison although they no longer contain the search terms. The fresh search includes [ConnectedForm.lean](../Upq/ConnectedForm.lean) and [RowProjection.lean](../Upq/Aq/RowProjection.lean). The latter collects the compact pair and both projections formerly treated in separate arguments for the tangent action and descent. Consequently, a change in the number of lines at the fixed paths may include the relocation of a proof. The total for the project counts every such proof in its new location. The point separation argument in `ReducedLevi.lean` is now in [BlockPoints.lean](../Upq/Aq/BlockPoints.lean).

The union of the fixed and current selections contains 189 paths. Including all of them at both dates gives 29,155 lines on 26 December and 22,673 now, of which 12,296 and 9,556, respectively, are theorem and lemma proofs. This counts the two new files in full.

The [file table](reduction.tsv) counts the entire mathematical sources including comments and blank lines. Its proof measure counts nonempty lines in theorem and lemma bodies after removing comments and the statement up to the outer value delimiter. It includes a line containing only `by`. Definitions, instances, structure fields, and proofs inside their values are counted separately. Only the Upq sources enter the totals. The calculation excludes imported libraries, verification files and mathematical exposition.

### Contributions to the reduction

The following numbers are differences from the second row of the comparison. A positive number denotes a reduction. A line containing both a declaration and the beginning of its value is assigned to the value. The fourth row includes imports, namespaces, common variables and notation. The last row accounts for blank lines and lines containing only comments.

| Source of the difference | All paths | Fixed selection |
| --- | ---: | ---: |
| Theorem and lemma proofs | 4,412 | 2,828 |
| Values of other declarations | 902 | 691 |
| Declaration statements | 243 | 196 |
| Common declarations and notation | 3,488 | 2,137 |
| Spacing and comments | 1,388 | 867 |

### Changes in the proofs themselves

The [list of theorem and lemma proofs](proof-bodies.tsv) compares the second and third rows of the source table. A match requires the same path and the same written declaration through the beginning of the proof, allowing changes of whitespace and the two changes of notation described above. Each such match is unique in both sources. This is a textual criterion. The same written declaration may depend on different section variables or auxiliary definitions.

| Scope | Matched proofs | Lines saved in shorter proofs | Lines added in longer proofs | Net saving in matches | Net saving elsewhere | Total proof lines saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Project | 5,397 | 2,385 | 140 | 2,245 | 2,167 | 4,412 |
| Fixed selection | 1,273 | 1,498 | 65 | 1,433 | 1,395 | 2,828 |

The penultimate column subtracts all unmatched revised proofs from all unmatched earlier proofs. It includes new auxiliary lemmas, replacements by library results, changes of statement and moves between files. The last column accounts for all of these changes, including the cost of a common lemma used in several shortened proofs.

### Individual proof lengths

The following table separates the body of each indicated proof from all theorem and lemma proofs in the same file. The labels give the file followed by the name in its source.

| Proof | Body on 26 December | Body now | File proofs on 26 December | File proofs now |
| --- | ---: | ---: | ---: | ---: |
| [`CompactProduct.connected`](https://github.com/kdwong/Trapa-Vogan-Upq/blob/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/Upq/Aq/CompactProduct.lean#L29) | 17 | 37 | 128 | 58 |
| [`CompactTangent.compactLevi_full`](../Upq/Aq/CompactTangent.lean#L114) | 8 | 1 | 144 | 29 |
| [`Section.lift_exists`](../Upq/Aq/Section.lean#L45) | 1 | 21 | 84 | 38 |
| [`Concentration.vanish`](../Upq/Aq/Concentration.lean#L174) | 10 | 4 | 111 | 65 |
| [`OneDegree.matching`](https://github.com/kdwong/Trapa-Vogan-Upq/blob/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/Upq/Aq/OneDegree.lean#L28) | 43 | 21 | 144 | 52 |
| [`InvariantComplex.cohomology`](../Upq/Aq/InvariantComplex.lean#L61) | 39 | 29 | 107 | 51 |
| [`MiddleCharacter.harishChandra`](../Upq/Aq/MiddleCharacter.lean#L49) | 20 | 2 | 160 | 47 |
| [`GeneratedQuotient.lowest_range`](../Upq/Aq/GeneratedQuotient.lean#L155) | 27 | 10 | 146 | 111 |
| [`Cyclic.iso_of_annihilator`](../Upq/Aq/Cyclic.lean#L39) | 30 | 4 | 44 | 20 |
| [`PositiveSpectrum.positive_of_regular`](../Upq/PositiveSpectrum.lean#L30) | 22 | 5 | 43 | 26 |
| [`EnvelopingDensity.envelopingDensity`](../Upq/EnvelopingDensity.lean#L21) | 24 | 11 | 46 | 11 |
| [`NormalizedCenter.coinduction`](../Upq/Aq/NormalizedCenter.lean#L41) | 47 | 34 | 132 | 68 |
| [`BlockWitness.Blocks.coordinates`](https://github.com/kdwong/Trapa-Vogan-Upq/blob/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/Upq/Aq/BlockWitness.lean#L84) | 11 | 4 | 87 | 44 |
| [`Simultaneous.same`](../Upq/Aq/Simultaneous.lean#L31) | 13 | 6 | 80 | 53 |
| [`ExtremalVectors.Simple.face`](../Upq/ExtremalVectors.lean#L24) | 22 | 8 | 36 | 22 |
| [`HeadFace.Simple.headFace`](../Upq/HeadFace.lean#L36) | 22 | 8 | 45 | 23 |
| [`JointFace.into`](../Upq/JointFace.lean#L22) | 13 | 4 | 33 | 25 |

Some proofs absorb steps previously isolated in auxiliary lemmas. For example, the proof of connectedness now gives the centralizer argument directly. The proof of the section now constructs the section from the parabolic counit. The two files have fewer proof lines in total, and the separate file for the Poincaré–Birkhoff–Witt projection is no longer needed.

### The fixed paths by subject

The [classification](areas.tsv) gives a single primary subject for each path. The final column gives the proof reduction after separating the earlier additions. Movement between files can increase the count for one subject and decrease it for another. The [subject table](subjects.tsv) also gives the change attributable to the earlier results and the number of direct references to library theorems.

| Subject | Paths | Lines on 26 December | Lines now | Proof lines on 26 December | Proof lines now | Proof lines saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Central characters | 6 | 983 | 601 | 461 | 249 | 212 |
| Cochains and concentration | 16 | 3,632 | 2,172 | 1,153 | 747 | 406 |
| Compact bounds | 7 | 1,732 | 1,094 | 780 | 492 | 288 |
| Compact characters | 24 | 5,539 | 4,680 | 2,550 | 2,271 | 279 |
| Endpoints | 7 | 478 | 474 | 71 | 71 | 0 |
| Enlargement and recovery | 13 | 1,782 | 1,495 | 840 | 726 | 114 |
| Induction in stages | 15 | 3,100 | 2,710 | 1,488 | 1,380 | 108 |
| Levi products | 7 | 1,409 | 1,047 | 601 | 395 | 206 |
| Multiplicity and quotients | 10 | 1,805 | 944 | 854 | 419 | 434 |
| Pairings and signatures | 11 | 626 | 658 | 293 | 289 | 19 |
| Parabolics and lines | 15 | 2,959 | 1,943 | 985 | 611 | 374 |
| Real induction | 25 | 1,289 | 1,315 | 442 | 430 | 11 |
| Recognition and positivity | 15 | 2,318 | 2,035 | 1,117 | 995 | 121 |
| Restricted modules | 12 | 1,203 | 994 | 581 | 329 | 244 |
| Theta lifting | 4 | 300 | 280 | 80 | 68 | 12 |

## Direct use of the foundations

[References.lean](../scripts/References.lean) reads the values of declarations, including auxiliary proofs. Within each project module it counts a named library theorem once, however many times it is applied. It excludes references occurring only in the statement of a declaration. The [earlier table](references26.tsv) and [revised table](references.tsv) identify the theorem and its source module in ABPTV, FPP or TauCeti. Named equations and injectivity theorems generated by Lean are included. This measure omits definitions, constructions and transitive dependencies. The last three columns partition the pairs by the library in which each theorem is declared. In particular, a reference to an FPP result whose proof uses ABPTV counts once under FPP.

| Scope | Revision | Modules with references | Distinct theorem names | Module and theorem pairs | ABPTV | FPP | TauCeti |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Project | 26 December | 119 | 229 | 605 | 9 | 515 | 81 |
| Project | Revised | 137 | 376 | 648 | 36 | 554 | 58 |
| Fixed selection | 26 December | 98 | 199 | 509 | 8 | 433 | 68 |
| Fixed selection | Revised | 98 | 289 | 522 | 31 | 446 | 45 |

The following applications occur in the proofs themselves. Each link gives the line where the imported theorem is applied. The revised table above records the full names.

| Application | Library | Theorem |
| --- | --- | --- |
| [Compact action on a Lie subalgebra](../Upq/Aq/Parabolic.lean#L41) | FPP | `connected_subpair` |
| [Tangent space of the compact Levi](../Upq/Aq/CompactTangent.lean#L79) | FPP | `mem_tangentRange_iff_annihilates_generators` |
| [Connectedness of a block centralizer](https://github.com/kdwong/Trapa-Vogan-Upq/blob/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/Upq/Aq/CompactProduct.lean#L61) | FPP | `finiteSemisimpleCentralizerConnected` |
| [Kernel of the Levi projection](../Upq/Aq/RootCount.lean#L44) | FPP | `relative_kernel_iff` |
| [Section of evaluation](../Upq/Aq/Section.lean#L58) | FPP | `exists_levi_counit` |
| [Vanishing outside the selected grade](../Upq/Aq/Concentration.lean#L172) | FPP | `vanishing_below` |
| [Compact relative cochains](https://github.com/kdwong/Trapa-Vogan-Upq/blob/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/Upq/Aq/CompactCochain.lean#L138) | FPP | `compact_embedding` |
| [Admissibility of the induced module](../Upq/Aq/UpperMultiplicity.lean#L132) | FPP | `induced_admissible` |
| [Multiplicity one](../Upq/Aq/GeneratedQuotient.lean#L163) | FPP | `compactHom_of_multiplicity_one` |
| [Uniqueness of the infinitesimal character](../Upq/Aq/SpectrumUnique.lean#L46) | FPP | `character_iff_permutation` |
| [Dominance and partial sums](https://github.com/kdwong/Trapa-Vogan-Upq/blob/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/Upq/Aq/WeightMultiplicity.lean#L26) | FPP | `weighted_sum_nonneg` |
| [Diagonal action on a root vector](../Upq/Aq/RootGrading.lean#L108) | ABPTV | `matrixDiagonal_lie_single` |
| [Vanishing of the bracket with the row sign matrix](../Upq/Word.lean#L54) | ABPTV | `matrixDiagonal_lie_single` |
| [Intertwining the twisted action](https://github.com/kdwong/Trapa-Vogan-Upq/blob/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/Upq/Aq/ScalarTwist.lean#L207) | ABPTV | `intertwines_of_generators` |
| [Existence of a maximal proper submodule](../Upq/SimpleQuotient.lean#L56) | ABPTV | `joint_noetherian` |
| [Irreducibility of the quotient](../Upq/SimpleQuotient.lean#L68) | ABPTV | `irreducible_of_coatom` |
| [Harish–Chandra property of a simple quotient](../Upq/SimpleQuotient.lean#L76) | FPP | `harishChandra_of_simple_subquotient` |
| [Simplicity for the enveloping algebra](../Upq/Connected.lean#L107) | FPP | `enveloping_isSimpleModule_of_connected` |
| [Density on a finite-dimensional subspace](../Upq/EnvelopingDensity.lean#L32) | FPP | `exists_smul_on_finite_subspace` |
| [Simultaneous density for two modules](../Upq/Aq/Cyclic.lean#L35) | FPP | `exists_smul_id_and_zero_on_finite_sets` |
| [Invariant representatives for the upper adjoint action](../Upq/UpperIrreducible.lean#L58) | FPP | `lie_stable_complement` |
| [Scalar endomorphisms](../Upq/EnvelopingDensity.lean#L30) | FPP | `envelopingEnd_scalar_of_finite_multiplicity` |
| [Integral orientation step of a block](../Upq/Aq/BlockWitness.lean#L45) | FPP | `unitaryOrientationStep_cast` |
| [Compact lifting](https://github.com/kdwong/Trapa-Vogan-Upq/blob/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/lean/Upq/GeneralCompact.lean#L41) | FPP | `exists_colinear_generalized_inverse` |
| [Positivity from the spectrum](../Upq/PositiveSpectrum.lean#L31) | ABPTV | `isPositive_of_nonnegative_eigenvalues` |

### Arguments in the revised proofs

**Parabolic subgroups.** In the [construction of the parabolic and Levi pairs](../Upq/Aq/Parabolic.lean) the block conditions specify the two Lie subalgebras. FPP's construction of a connected subpair supplies the action of the compact group, and equivariance of its differential gives the inclusion of the compact Lie algebra. In [CompactTangent](../Upq/Aq/CompactTangent.lean), FPP identifies the image of the tangent map of a quotient by testing the generators of its defining ideal. Here the generators are the entries outside the prescribed blocks. The [description of the nilradical](../Upq/Aq/RootCount.lean) and its [injection into the compact quotient](../Upq/Aq/CompactInduced.lean) use FPP’s identification of the kernel of the Levi projection with the image of the radical. The [connectedness proof](../Upq/Aq/CompactProduct.lean) uses connectedness of the centralizer of the diagonal element whose entries are the block indices.

**The normalized inducing module.** For $`\mathfrak g=\mathfrak q\oplus\overline{\mathfrak u}`$, FPP's parabolic Poincaré–Birkhoff–Witt theorem supplies a Levi-equivariant counit. The [section of evaluation](../Upq/Aq/Section.lean) follows by applying the rational coinduction theorem to this counit. The [restriction to the middle factor](../Upq/Aq/MiddleCharacter.lean) uses the matrix formula for the real structure and the criterion for an irreducible admissible module to be Harish–Chandra. [Induction from a character](../Upq/Aq/InducingLine.lean) still requires the calculation of the differential of the given determinant character.

**Relative cohomology.** FPP supplies the [restriction of an injective resolution](../Upq/Aq/RestrictedInjectives.lean) and the action on the [relative exterior powers](../Upq/Aq/CochainEquivalence.lean). The [cohomology of upper invariants](../Upq/Aq/InvariantComplex.lean) follows from exactness on the sequences defining cycles and boundaries and naturality for operators commuting with the upper factor. In the [concentration argument](../Upq/Aq/Concentration.lean), the grading of the opposite nilradical is strictly negative. The coinduced module has no vectors below the inducing weight, and evaluation is injective at that weight. The exterior power is spanned by vectors of smaller grade together with its highest exterior vector in the middle degree. Consequently a relative cochain vanishes outside that degree. In that degree evaluation on the determinant line determines the cochain.

**Admissibility and multiplicity.** In [UpperMultiplicity](../Upq/Aq/UpperMultiplicity.lean), restriction of the rational coaction followed by an injective intertwining map embeds the compact Hom space into one of finite dimension. [CompactMultiplicity](../Upq/Aq/CompactMultiplicity.lean) uses FPP's finiteness theorem for the derived Zuckerman functor and passage to subquotients. [GeneratedQuotient](../Upq/Aq/GeneratedQuotient.lean) uses the compact Hom theorem for multiplicity one. For [finite coinduction](../Upq/Aq/FiniteCoinduction.lean) the hypothesis bounds the image under evaluation of each compact isotypic space. Admissibility of the entire inducing module would be a stronger hypothesis.

**Irreducibility and signatures.** The [connected compact pair](../Upq/Connected.lean) permits direct use of simplicity over the enveloping algebra. The [density argument](../Upq/Aq/Cyclic.lean) then applies simultaneous density on two finite sets. The [compact lifting argument](../Upq/GeneralCompact.lean) uses a colinear generalized inverse. The [positivity argument](../Upq/PositiveSpectrum.lean) uses ABPTV’s criterion for a symmetric operator with nonnegative eigenvalues. The [multiplicity form](../Upq/MultiplicityTrace.lean) is FPP's Hermitian trace form. The evaluation of that trace on the specified orthonormal basis and the relation with the signature criterion belong to the argument for the given representations.

**Upper adjoint invariants.** Let $`N`$ be a subspace of the universal enveloping algebra stable under the adjoint action of the upper compact factor. Restrict the rational adjoint action along the [projection onto this factor](../Upq/Aq/RowProjection.lean). By FPP's formula for the differential, the resulting action of the Lie algebra is the projected adjoint action. The stable complement theorem yields an invariant complement $`S`$ of $`N`$. If $`u=x+y`$ with $`x\in N`$ and $`y\in S`$ represents an invariant class, then the derivative of $`y`$ in every compact direction belongs to $`N\cap S=0`$. Thus $`y`$ is an [invariant representative](../Upq/UpperIrreducible.lean). This argument uses no external assertion of the project. In the irreducibility of the upper invariant subspace and in [simplicity](../Upq/Aq/Simple.lean) and [recognition](../Upq/Aq/Recognize.lean), the sole remaining external assertion is the one concerning vector covectors. The more general statement for abstract compact actions still uses the resolution into compact types.

**Weights and characters.** For the [comparison of lowest compact types](../Upq/BlockEquality.lean), FPP supplies the strictly increasing grading of the blocks, its supporting inequality for the compact norm, and the description of equality in the two rows. Applied to the differences of the entries, the partial sum inequalities force equality against this grading. The description of the two rows then gives constancy on each block and the two possible orientation offsets. This replaces the entire auxiliary argument in `RowComparison.lean`. For the [bounds on the shifted entries](../Upq/BlockCenter.lean), the FPP progressions for the two rows give the first upper entry and the bound for every lower entry directly. This also removes the independent computation in `RowBlocks.lean`. The [parity calculation](../Upq/Aq/BlockWitness.lean) uses FPP's formula for twice the orientation offset. The dominance inequality for [weight multiplicities](../Upq/Aq/WeightMultiplicity.lean) is FPP's inequality for weighted partial sums applied to the difference of the two weights. The [increase of height](../Upq/SignedHeight.lean) is the chamber reflection formula with sign $`+1`$. For [nested parabolics](../Upq/Aq/NestedDeterminant.lean), equality of determinant characters follows from equality of their differentials on the connected compact Levi by FPP's uniqueness theorem for group-like elements.

**Infinitesimal characters and compact types.** The [central character comparison](../Upq/Aq/NormalizedCenter.lean) uses the action of the enveloping algebra on coinduction, and [uniqueness of the spectrum](../Upq/Aq/SpectrumUnique.lean) follows from the unitary characterization by permutations. The [parameter calculation](../Upq/Aq/BlockWitness.lean) uses the definition of membership in an induced series. The [bound on compact types](../Upq/Aq/CompactMaximum.lean) permits equal grading parameters. The vanishing theorem for strictly negative gradings alone cannot give that bound. For the [compact Weyl sum](../Upq/Aq/Blattner.lean), the same reduction to the identity term applies to the Levi pairing, the [three-row criterion](../Upq/Aq/ThreeRows.lean), the [stable multiplicity](../Upq/Aq/StableMultiplicity.lean), and the [signed Euler sum](../Upq/Aq/SignedEuler.lean). The [Euler characteristic calculation](../Upq/Aq/EulerFormula.lean), [criterion for the character](../Upq/Aq/CharacterCriterion.lean) and [exchange of adjacent blocks](../Upq/Aq/LocalExchange.lean) retain the ordered blocks and weights of the paper.

**Action of the compact Lie algebra.** In the [description of the compact subalgebra](../Upq/Tangent.lean), FPP identifies the range of the differential with the block diagonal matrices. A nonzero map from the prescribed compact type carries its [highest weight vector](../Upq/Central.lean) to a nonzero vector. The formula for the action of the diagonal follows from the expansion in matrix entries. For the [bound on the weights](../Upq/Aq/CompactMaximum.lean), stability under the matrix units implies stability under the whole Lie algebra. For the [occurrence of a simple quotient](../Upq/Aq/CenteredClass.lean), a morphism vanishing on the preceding submodule factors through the last quotient by the FPP factorization theorem.

**Intertwiners of compact modules.** The [matrix units of the compact product](../Upq/Highest.lean) are indexed by the pairs $`(i,j)`$ with $`\mathrm{sign}(i)=\mathrm{sign}(j)`$. The condition on a map $`T`$ is membership in FPP's intertwiner space for these pairs. On [inflating a lower compact type](../Upq/LowerMultiplicity.lean), the matrix units of the first block act by zero and the units of the second block act by their original operators. Thus the intertwining equations in the two blocks say respectively that the image is fixed by the upper factor and that the map commutes with the lower action. These are exactly the two conditions in the original statements using `LowerMap`. The [proof of compact reciprocity](../Upq/CompactFrobenius.lean) now uses the resulting map directly.

For a compact module $`L`$ and a space $`U`$ on which the matrix units act, the [space of intertwiners](../Upq/CyclicFactor.lean) is FPP's `ClassicalFPP.BalancedTensor.intertwiners` indexed by pairs of matrix indices. Suppose that two actions commute on $`U`$, that $`L,N`$ are simple for the respective actions and that intertwiners $`f:L\to U`$ and $`g:N\to U`$ satisfy $`f(x)=g(y)`$ for nonzero $`x\in L`$, $`y\in N`$. Evaluation at $`x`$ is injective on the first intertwiner space by simplicity of $`L`$. Its image is stable under the second action and contains $`g(y)`$, hence contains $`g(N)`$. Inverting evaluation on its image gives the [simultaneous bilinear map](../Upq/CommutingFactors.lean). [Uniqueness and additivity in compact reciprocity](../Upq/Evaluation.lean) use closure under subtraction and finite sums. The [trace comparison](../Upq/Aq/CompactPair.lean) and [normalization](../Upq/Aq/Normalization.lean) use linearity of the same space. The [adjoint formula](../Upq/MultiplicityTrace.lean) and [precomposition with a compact map](../Upq/CompactPicture.lean) are shared by the ordinary and determinant-twisted compact pictures. A [change of coefficient space](../Upq/Aq/ListAction.lean) uses FPP's equivalence of intertwiner spaces by postcomposition.

**Other simplifications.** Several arguments particular to this paper also occur more than once. An [identity for products of operators](../Upq/Position.lean) permits one to pass an intertwiner through an ordered product. [Separating a tensor position](../Upq/PeelProduct.lean) then applies to both the symmetric and the alternating calculations. The [reversal of the product](../Upq/ReverseLines.lean) treats both signs together. For the [restriction of the compact action](../Upq/AuxiliarySpace.lean) an arbitrary injection of the coordinate indices suffices. Restriction away from the first, last or any chosen coordinate is a special case. For the [two commuting factors](../Upq/JointFace.lean) one applies the same fact about an intertwiner twice. The inverse image of a stable subspace containing the image of one nonzero vector is the entire simple source. These savings are included in the line counts. They do not constitute additional applications of the library theorems.

### Separate results on compact forms and principal symbols

Before the simplification, two further arguments had been completed. The [negative eigenspace](../Upq/CompactNegative.lean) of the compact pairing reduces the sign question to the [invariant negative subspace](../Upq/CompactPairing.lean). For the filtration by degree in the enveloping algebra, [exactness on compact invariants](../Upq/CompactInvariants.lean), [rationality of the adjoint action](../Upq/AdjointFiltration.lean) and FPP's [principal symbol](../Upq/PrincipalSymbol.lean) give the [lifting of invariant symbols](../Upq/Symbols.lean).

The first argument added 61 lines, of which 36 are proof lines. The second added 306 lines, of which 218 are proof lines. The four former external inputs were `compactSpectral`, `reynolds`, `adjointRational` and `pbw`. The simplification is measured after accounting for those 367 lines, including 254 proof lines.

## Verification

The [project check](../../docs/publishing.md) passed for [all 1,144 project modules](verified.json) and [Audit.lean](../Audit.lean). The [dependency report](dependencies.txt) records 25 external declarations for [Theorem 1.1](https://github.com/kdwong/Trapa-Vogan-Upq/tree/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/docs/knowledge/paper) and 31 for each of the eight forms of [Theorem 1.3](https://github.com/kdwong/Trapa-Vogan-Upq/tree/341f7f86e0c22de9004c3c2cdc5ce5e0bb10a7a6/docs/knowledge/paper). The two proofs have 19 in common. Corollary 1.4 uses their union of 37 declarations. The only further axioms are `propext`, `Classical.choice` and `Quot.sound`. None of the proofs depends on `sorryAx`.

The [kernel replay](../scripts/Replay.lean) checked 16,211 project declarations and all 8,554 library declarations in their transitive dependency closure among the ABPTV, FPP, TauCeti and supporting modules. The [report](replay.txt) records the 2,020 foundation modules and 88 supporting modules inspected. It lists 32 unsafe or partial declarations. No checked declaration refers to them. The external assertions remain hypotheses. Replay checks their types and the proofs that use them.

A replay that included unused library declarations rejected a cached ABPTV result on smooth coinduction. Fresh compilation of the same source succeeded and gave a different declaration type. The theorem lies outside the transitive dependency closure of Upq. The [diagnostic](replay-library-diagnostic.txt) records the precise declaration and the comparison.

The [external dependency comparison](assumptions.tsv) covers the 239 earlier declarations and 42 additional checks. Changes in external inputs are recorded by name. The [comparison of statements](../scripts/compare_proofs.py) distinguishes 27 retained declarations, including the definitional identification of the classification predicate in [Audit.lean](../Audit.lean), from ten revised declarations. It checks the revised statements against their recorded texts. It also checks that every added dependency on an earlier proof is among the named replacements. These checks do not assert that two sets of external hypotheses are equivalent.

| Result | 26 December | Current |
| --- | ---: | ---: |
| Theorem 1.1 | 31 | 25 |
| Theorem 1.3 | 34 | 31 |
| Corollary 1.4 | 42 | 37 |

The [proof of compact reciprocity](../Upq/CompactReciprocity.lean#L63) replaces an independent assumption with three inputs already present in the project. In particular, Theorem 1.3 now uses highest weight interpolation through this proof. The [reference catalogue](../../docs/knowledge/paper/admissions.md) distinguishes the supporting theorems from the identifications still assumed.

### External hypotheses of the intermediate theorems

The [enumeration](../scripts/ProjectAxioms.lean) follows types and values through private and auxiliary declarations. It compares 6,938 [earlier names](theorems26.tsv) and 6,839 [current names](theorems.tsv). Of the 6,592 names in common, 5,960 have unchanged sets of project axioms, and 132 have strictly smaller sets. The [remaining changes](theorem-changes.tsv) include revised external inputs and dependencies on complete reducibility through the lifting of compact invariants. A common name alone does not guarantee an unchanged statement.

### Sources of the imported results

The [list of sources](foundations.tsv) records 327 modules of ABPTV and 183 of TauCeti, relative to ABPTV revision `3447f7ae`. The [ABPTV supplement](abptv-changes.zip) contains 11 modules with local revisions, four additional modules and 53 with differences confined to line endings. It also records 1,060 modules of FPP-Level-p at revision `44f13f41` and 448 further modules from the whole-paper FPP sources. The [FPP supplement](whole-paper.zip) contains the latter files and 13 files from that FPP-Level-p revision. Of the 1,060 modules from the reorganized FPP library, 996 agree with the revision up to line endings and 64 differ only in imports. These include the additional Mathlib import. In particular, the quotient argument in [CenteredClass](../Upq/Aq/CenteredClass.lean) invokes the factorization theorem in the revised FPP file `SelectedConstituentCommonSource.lean`. Each entry includes the two SHA-256 digests before and after these adjustments. The [verification instructions](../../docs/blueprint/Continuation.md) give the commands for the project and library checks.
