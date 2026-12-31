# First signatures and unitarity for $`U(p,q)`$

The source is the reviewed manuscript of 14 December 2026. The blueprints for [Theorem 1.1](index.html#T) and [Theorem 1.3](Aqlambda/index.html#T) give the mathematical arguments and link to the proofs. See the [overview](../progress.md) for the scope of each result and the [assumptions](../knowledge/paper/admissions.md) and [their use in the two proofs](../knowledge/paper/dependence.md#which-assumptions-are-used).

## Main results

- [Theorem 1.3](../../lean/Upq/Aq/Main.lean#L54) is `Upq.theorem13`. For an irreducible Harish–Chandra module with infinitesimal character in $`\rho_{p+q}+\mathbb Z^{p+q}`$ up to permutation, unitarizability is equivalent to a nonzero weakly fair character presentation. [The formulation for arbitrary unitary characters](../../lean/Upq/Aq/Main.lean#L103) specifies a one-dimensional Levi module, the shifted differential on each root and an isomorphism with the normalized derived functor. No lowest compact type or regularity is required.
- [Corollary 1.4](../../lean/Upq.lean) is `Upq.corollary14`. Its three equivalent assertions use exactly the hypotheses and normalization of Theorem 1.1.
- [Theorem 1.1](../../lean/Upq/Main.lean) is exported as `Upq.theorem11` and `Upq.first_signatures`. The latter has type `G.Theorem11` for every pair `G`. The [definitions](../../lean/Upq/Statement.lean) specify the central character, the lowest type, its multiplicity and the four families of dominant changes in (1).
- [Theorem 18.1 for lists](../../lean/Upq/ListCriterion.lean) is `Upq.Angular.list_criterion`. The conclusion is nonnegativity on the entire weight space before taking the radical quotient. In the setting of Section 5, [`Upq.Datum.upper_fixed_positive`](../../lean/Upq/Main.lean) gives strict positivity on every full isotypic component fixed by the upper factor.
- [Proposition 10.2](../../lean/Upq/EndpointTests.lean) is `Upq.Angular.Opposition.delete_endpoint`. Both choices are included, with the prescribed order in the case of ties.

## Theorem 1.3

The [logical dependence of the two proofs](../knowledge/paper/dependence.md) differs from the manuscript in §27. The formal proof uses [Theorem 18.1 for lists](../../lean/Upq/ListCriterion.lean#L9) in [row deletion](../../lean/Upq/Aq/LeadingSign.lean#L15). Neither principal theorem depends on the other.

The [general reduction](../../lean/Upq/Aq/Reduction.lean) treats the compact case separately. At positive ranks it suffices to prove the assertion when $`2p<q`$ and the space of $`U(p)`$-invariants is nonzero. In this range the [rank inequalities](../../lean/Upq/Aq/RankSigns.lean), [prescribed intervals](../../lean/Upq/Aq/Prescription.lean) and [identification by compact multiplicities](../../lean/Upq/Aq/CompactTests.lean) yield the [required presentation](../../lean/Upq/Aq/OriginalRank.lean).

For general $`p,q>0`$ the enlargement of [Lemma 30.1](../../lean/Upq/Aq/StableMultiplicity.lean#L141) supplies both a type with trivial upper row and the type retaining the original multiplicity in (138). The first gives the presentation at the larger rank. The second [determines the exterior signatures](../../lean/Upq/Aq/Retraction.lean#L56). The proof [cancels the two common exterior factors](../../lean/Upq/Aq/Recovery.lean#L52) in the Langlands parameters at one sufficiently large exponent. It needs this assertion only for irreducible enlargements with a common shifted integral middle character. The more general assertion of Lemma 30.2 is unnecessary.

## The crossing case of Theorem 1.1

Write $`W`$ for the original weight space in the enlarged representation with the marked coordinate omitted. A [common highest vector](../../lean/Upq/ExtremeTests.lean) gives the isometric embedding of the original simple representation and the equivariant map from the two compact factors. The [span of the lowerings](../../lean/Upq/CrossWords.lean) contains this embedded representation. In the contragredient left factor the sum of the diagonal weights increases by one at each lowering. Consequently only one lowering can contribute to $`W`$. Orthogonality of different diagonal weights gives the inclusion in the [direct image](../../lean/Upq/DirectImage.lean). The [nonnegativity on this image](../../lean/Upq/SecondOpposition.lean) therefore yields the required sign by equivariance and isometry.

This supplies the final hypothesis of [the compact criterion](../../lean/Upq/ConcreteCriterion.lean). The [reduction of a single negative square](../../lean/Upq/Reduction.lean) and the [compact realization](../../lean/Upq/CompactRealization.lean) now give the [deduction in Section 20](../../lean/Upq/FromLists.lean). The proof does not require the general index identities (10) and (24), Lemma 10.5, or the general partial trace argument in Section 16.

## Verification

The [1,170 project modules](../../lean/verification/verified.json) were checked by kernel replay. Lean rechecked the 21 new or modified files, the three principal files and [Audit.lean](../../lean/Audit.lean). The [dependency report](../../lean/verification/dependencies.txt) records 10 project axioms for [Theorem 1.1](../knowledge/paper/dependence.md#which-assumptions-are-used) and 18 for each of the eight forms of [Theorem 1.3](../knowledge/paper/admissions.md#cohomological-ranges-and-induction-in-stages). The two proofs have 6 in common. Corollary 1.4 uses their union of 22 declarations. The only further axioms are `propext`, `Classical.choice` and `Quot.sound`. None of the proofs depends on `sorryAx`.

The [kernel replay](../../lean/scripts/Replay.lean) checked 16,611 project declarations and all 8,554 library declarations in their transitive dependency closure among the ABPTV, FPP, TauCeti and supporting modules. The [report](../../lean/verification/replay.txt) records the 2,020 foundation modules and 88 supporting modules inspected. It lists 32 unsafe or partial declarations. No checked declaration refers to them. The project axioms remain hypotheses. Replay checks their types and the proofs that use them.

A replay that included unused library declarations rejected a cached ABPTV result on smooth coinduction. Fresh compilation of the same source succeeded and gave a different declaration type. The theorem lies outside the transitive dependency closure of Upq. The [diagnostic](../../lean/verification/replay-library-diagnostic.txt) records the precise declaration and the comparison.

The [build instructions](../publishing.md) give the Lake commands and list the included dependency sources. The [comparison](../../lean/verification/reduction.md) records the archived baselines and the scope of the reduction.
