# Hypotheses of Theorem 1.1

[Deductions from the external theorems](Justification.md) gives the mathematical arguments for these specializations, including the abstract compact actions and the uniform analytic estimate.

The [catalogue of assumptions](admissions.md) separates the cited results from the additional hypotheses in each application. See also the [logical dependence of the principal results](dependence.md).

The proof of [Theorem 1.3](../../../lean/Upq/Aq/Main.lean) uses part of this list and the separate [hypotheses on character induction](CharacterInduction.md). The [dependency report](../../../lean/verification/dependencies.txt) distinguishes the inputs for each theorem.

The theorem in [Main.lean](../../../lean/Upq/Main.lean) concerns the algebraic Harish–Chandra pair of $`U(p,q)`$. Its [statement](../../../lean/Upq/Statement.lean) quantifies over the module, its invariant Hermitian form and a single specified lowest type. The ambient category is [ABPTV’s category of algebraic modules](../../../lean/vendor/ABPTV/LanglandsLean/RepresentationTheory/HarishChandra/Modules/Category.lean#L40). Its Harish–Chandra objects satisfy finite generation and admissibility. Both identifications are checked in [Audit.lean](../../../lean/Audit.lean). The matrix coordinates, compact highest weights and central character use the conventions of FPP. The module is independent of any choice of induction parameters.

The [axiom report](../../../lean/verification/dependencies.txt) for both `Upq.theorem11` and `Upq.first_signatures` lists `propext`, `Classical.choice` and `Quot.sound`, together with the following 25 project axioms. The links give the exact hypotheses, including the conditions on the maps. Several declarations collect more than one classical assertion. The report records dependence on these statements. Their derivation from the cited literature is outside the formal proof.

The [finite dimension of the isotypic components](../../../lean/Upq/CompactTheory.lean) follows from admissibility. The proofs of [compact splitting](../../../lean/Upq/GeneralCompact.lean), [existence of simple quotients](../../../lean/Upq/SimpleQuotient.lean) and [density of the enveloping algebra on finite-dimensional subspaces](../../../lean/Upq/EnvelopingDensity.lean) use the algebraic pair, [connectedness](../../../lean/Upq/Connected.lean) and the Jacobson density theorem. These statements require no additional external hypotheses.

## Compact representations of a single unitary group

In this paragraph names belong to `Upq.Angular.Space.External`. A rational compact representation is finite dimensional, has integral torus weights, and satisfies the matrix unit relations and $`E_{ij}^*=E_{ji}`$ as in [CompactModule](../../../lean/Upq/CompactModule.lean).

| Declaration | Assertion used |
| --- | --- |
| [`simple`](../../../lean/Upq/CompactHighest.lean) | Every dominant integral weight is the highest weight of a simple compact representation. |
| [`highestCopy`](../../../lean/Upq/CompactHighest.lean) | A nonzero highest vector of the specified weight belongs to the image of an isometric equivariant embedding of that simple type. |
| [`highestLine`](../../../lean/Upq/OppositionForm.lean) | The highest weight space of a simple representation has dimension one. |
| [`complete`](../../../lean/Upq/OrthogonalTypes.lean) | Every rational compact representation has an orthogonal decomposition into simple subrepresentations. |
| [`dominance`](../../../lean/Upq/CompactPieri.lean) | The initial sums of a weight of a simple representation are bounded by those of its highest weight. |
| [`pieri`](../../../lean/Upq/CompactPieri.lean) | The highest weights in the defining and dual defining tensor products are precisely the dominant single-coordinate additions and subtractions. |
| [`permutation`](../../../lean/Upq/PermuteTypes.lean) | Permutation of the matrix units is effected by an isometry. |

## The algebraic pair and the product compact group

All remaining names belong to `Upq.External`. The group is $`U(p,q)`$ and its compact group is $`U(p)\times U(q)`$. See also the [compact conventions](PrincipalSeries.md).

| Declaration | Assertion used |
| --- | --- |
| [`standardPair`](../../../lean/Upq/StandardPair.lean#L9) | The algebraic pair with the specified matrix coordinates and compact types exists in every rank. |
| [`hcDifferential`](../../../lean/Upq/CompactTheory.lean) | The compact differential of a Harish–Chandra module is rational, gives the same isotypic components and realizes multiplicities on highest vectors. |
| [`compactResolution`](../../../lean/Upq/CompactTheory.lean) | Locally finite rational representations admit the canonical isotypic projections, with finite support on each vector. |
| [`compactPieri`](../../../lean/Upq/CompactTheory.lean) | The single-box Pieri rules for the two rows identify the corresponding highest multiplicity spaces. |
| [`highestHom`](../../../lean/Upq/Interpolation.lean) | An equivariant endomorphism can carry a given nonzero highest vector to any specified highest vector of the same weight. |
| [`lowerCopy`](../../../lean/Upq/LowerMultiplicity.lean) | A stable subspace containing a highest vector of weight $`(0,\delta)`$ contains a copy of the simple lower representation of weight $`\delta`$. |
| [`cartanProduct`](../../../lean/Upq/Schur.lean) | The tensor product has finite compact support and the sum of the highest weights occurs with multiplicity one. |
| [`tensorWeyl`](../../../lean/Upq/Schur.lean) | The extremal Weyl inequalities bound a coordinate of a tensor constituent by the corresponding coordinate of one factor plus an extremal coordinate of the other. |

## Enveloping algebras and invariant theory

| Declaration | Assertion used |
| --- | --- |
| [`traceGenerators`](../../../lean/Upq/TraceTheorem.lean) | For the two-vertex quiver the invariant polynomial $`\mathrm{tr}(Y L(X)(Z))`$ of multidegree $`(n,1,1)`$ belongs to the unrestricted span of products of traces of paths. Lean proves the simultaneous differential condition and the restriction to multidegree $`(n,1,1)`$. |
| [`contractionGenerators`](../../../lean/Upq/VectorCovectors.lean) | After removal of the upper diagonal block, the general linear invariants are generated by pairwise contractions and entries of the lower block. Lean proves the degree restriction. |

The [common grading argument](../../../lean/Upq/GradedSpan.lean#L11) proves that the component of a homogeneous degree belongs to the span of the generators of that degree.

## Parabolic induction, oscillator representations and the compact picture

The [compact Frobenius multiplicity](../../../lean/Upq/CompactReciprocity.lean#L63) follows from entries 9, 12 and 13 of the [catalogue](admissions.md) and the universal property of the inducing functional.

The [oscillator hypotheses](Oscillator.md) and [principal series hypotheses](PrincipalSeries.md) specify the normalizations and references. In particular the common finite measure is constructed from the unweighted Cartan measure, and the elementary intertwiners precede the calculation of the normalized opposition form.

| Declaration | Assertion used |
| --- | --- |
| [`realParabolicSupport`](../../../lean/Upq/Parabolic.lean) | Wong–Zhang's real parabolic construction, compact Frobenius reciprocity and Blattner's formula supply an occurring base type and a nonzero Levi weight term for each occurring type. The initial sum inequalities are deduced in the project. |
| [`ordinaryFock`](../../../lean/Upq/OscillatorResults.lean#L192) | The ordinary stable-range realizations give orthogonal compact summands, [reciprocity](../../../lean/Upq/SeeSaw.lean), duality, the invariant integral on tensors in the convergent range and the vacuum coefficients for two additional columns. The common finite measure, descent of the form and assembly of the tower are [proved](../../../lean/Upq/OscillatorResults.lean#L204). |
| [`flag`](../../../lean/Upq/ParabolicParameters.lean) | Normalized complete isotropic flag induction gives a Harish–Chandra module with the required compact induction and differential. |
| [`temperedBlocks`](../../../lean/Upq/ParabolicParameters.lean) | For the prescribed rectangles and trapezoids with trivial residual factor, the zero-parameter flag module is irreducible with the indicated lowest type. |
| [`upperParameters`](../../../lean/Upq/ParabolicParameters.lean) | For those blocks the classification gives nonnegative radial parameters, their infinitesimal-character entries and identification of the simple quotient containing the specified type. |
| [`blockLowestInQuotient`](../../../lean/Upq/ParabolicParameters.lean) | With the specified zero-residual blocks, irreducibility and the indicated lowest type at zero, that type survives in every simple quotient in the closed positive chamber. |
| [`integrateLower`](../../../lean/Upq/CompactIntegral.lean) | For each compact point the integrated isometry of the lower representation is compatible with all differential intertwiners. |
| [`compactModel`](../../../lean/Upq/FlagIntertwiners.lean#L142) | The common compact picture for all real exponents and orders gives the opposite-parameter pairing, the cone transitions and the rank-one plane intertwiners with their regular integral coefficients and a common nonzero specialization. |

## Internal implications

The [plane coefficient identity](../../../lean/Upq/FlagIntertwiners.lean#L70) follows from the regular beta calculation by passage to the limit. The [exchange of adjacent flags](../../../lean/Upq/AdjacentFlags.lean#L77) follows from the existence of a flag and the common compact picture. Thus entry 27 of the [catalogue](admissions.md) is a theorem.

The [deletion assertion](../../../lean/Upq/EndpointTests.lean), the [list criterion](../../../lean/Upq/ListCriterion.lean), the [reduction of a negative square](../../../lean/Upq/Reduction.lean) and the [final equivalence](../../../lean/Upq/Main.lean) are theorems. None is among the external declarations above.
