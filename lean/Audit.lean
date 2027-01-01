import Upq

#print Langlands.RealCoveringGroups.IsGKModule
#print Langlands.RealCoveringGroups.IsHarishChandraModule
#print ClassicalFPP.Representations
#print Langlands.HarishChandra.GK
#print ClassicalFPP.JointlySimple
#print Upq.UnitaryPair.pair
#check fun {p q : ℕ} (G : Upq.UnitaryPair p q) ↦
  (rfl : ClassicalFPP.Representations.{0} G.pair = Langlands.HarishChandra.GK.{0} G.algebraic.pair)
#print ClassicalFPP.GKCoordinates.Compatible
#print ClassicalFPP.GKCoordinates.HarishChandra

/- The two expressions are checked by definitional equality alone. -/
#check fun {p q : ℕ} (G : Upq.UnitaryPair p q) (X : ClassicalFPP.Representations.{0} G.pair) ↦
  (X.isGK : Langlands.RealCoveringGroups.IsGKModule
    G.algebraic.pair X.compactAction X.lieAction)
#check fun {p q : ℕ} (G : Upq.UnitaryPair p q) (X : ClassicalFPP.Representations.{0} G.pair) ↦
  (rfl : X.IsHarishChandra = Langlands.RealCoveringGroups.IsHarishChandraModule
    G.algebraic.pair X.compactAction X.lieAction)

#print axioms Langlands.HarishChandra.joint_noetherian
#print axioms ClassicalFPP.Representations.IsIrreducible.scalar
#print axioms Upq.UnitaryPair.compactSection
#print axioms Upq.UnitaryPair.simpleQuotient
#print axioms Upq.UnitaryPair.finite_space
#print axioms Upq.Compact.negative_eigenspace
#print axioms Upq.Compact.reynolds
#print axioms Upq.Kernel.adjointRational
#print axioms Upq.Kernel.PBW.lower
#print axioms Upq.Kernel.PBW.equivariant
#print axioms Upq.Kernel.PBW.symmetrize
#print axioms Upq.UnitaryPair.envelopingDensity
#print axioms Upq.Aq.CompactProduct.cyclic
#print axioms Upq.UnitaryPair.firstTests_of_unitary
#print axioms Upq.UnitaryPair.theorem11_compact
#print axioms Upq.UnitaryPair.unitary_of_no_negative
#print axioms Upq.Datum.first_iff
#print axioms Upq.Datum.double_positive
#print axioms Upq.Datum.segment_choice
#print axioms Upq.Datum.contribution_positive
#print axioms Upq.Datum.lifted_norm_le
#print axioms Upq.liftCharacter_integral
#print axioms Upq.Fock.SeeSaw.stable
#print axioms Upq.ThetaFamily.convergence
#print axioms Upq.ThetaFamily.transport
#print axioms Upq.Datum.lift_negative
#print axioms Upq.Datum.reduce
#check Upq.Datum.reduce
#print Upq.Datum.Reduced
#print axioms Upq.Angular.SignPredicates.criterion_of_sections
#check Upq.Angular.SignPredicates.criterion_of_sections
#print axioms Upq.Hermitian.triple
#print axioms Upq.Hermitian.intersection
#check Upq.Hermitian.intersection
#print axioms Upq.Datum.compact_realization
#check Upq.Datum.compact_realization
#print axioms Upq.Angular.Opposition.criterion
#check Upq.Angular.Opposition.criterion
#print axioms Upq.of_list_criterion
#check Upq.of_list_criterion
#print axioms Upq.Picture.OnWeights.polynomial
#check Upq.Picture.OnWeights.polynomial
#print axioms Upq.auxiliary_exchange
#check Upq.auxiliary_exchange
#print axioms Upq.Angular.Order.hermitian
#print axioms Upq.Angular.Order.polynomial_adjoint
#print axioms Upq.Angular.Order.Realization.radical
#print axioms Upq.Angular.Order.endpoint_of_singular
#check Upq.Angular.Order.endpoint_of_singular
#print axioms ClassicalFPP.ABPTV.lie_stable_complement
#print axioms Upq.Aq.RowProjection.lie_inclusion
#print axioms Upq.UnitaryPair.liftUpperAdjoint
#print axioms Upq.Compact.upper_reynolds
#print axioms Upq.Kernel.PBW.fixed_mem
#print axioms Upq.Kernel.PBW.fixed_mem_of_lift
#print axioms Upq.UnitaryPair.upper_irreducible
#check Upq.UnitaryPair.upper_irreducible
#print axioms Upq.Angular.Space.Rational.subrank
#print axioms Upq.Angular.Space.Simple.stable_image
#print axioms Upq.Angular.Space.Simple.face
#print axioms Upq.Angular.Space.Simple.headFace
#print axioms Upq.Angular.JointFace.into
#print axioms Upq.Angular.Order.everywhere_iff
#check Upq.Angular.Order.everywhere_iff
#print axioms Upq.Angular.Opposition.upper_bound
#check Upq.Angular.Opposition.upper_bound
#print axioms Upq.Angular.Opposition.upper_point
#check Upq.Angular.Opposition.upper_point
#print axioms Upq.Angular.Opposition.tests_iff
#check Upq.Angular.Opposition.tests_iff
#print axioms Upq.Angular.Opposition.first_residue_nonnegative
#check Upq.Angular.Opposition.first_residue_nonnegative
#print axioms Upq.Angular.Order.scalar_order
#check Upq.Angular.Order.scalar_order
#print axioms Upq.Angular.Opposition.lemma_7_2
#check Upq.Angular.Opposition.lemma_7_2
#print axioms Upq.Angular.Opposition.poles
#check Upq.Angular.Opposition.poles
#print axioms Upq.Angular.Opposition.equal_counts
#check Upq.Angular.Opposition.equal_counts
#print axioms Upq.Angular.Opposition.lower_counts
#check Upq.Angular.Opposition.lower_counts
#print axioms Upq.Angular.Order.cyclic_weight
#check Upq.Angular.Order.cyclic_weight
#print axioms Upq.Angular.Order.endpoint_moments
#check Upq.Angular.Order.endpoint_moments
#print axioms Upq.Angular.Opposition.remove_portion
#check Upq.Angular.Opposition.remove_portion
#print axioms Upq.Angular.Opposition.below_point
#check Upq.Angular.Opposition.below_point
#print axioms Upq.Angular.Order.compressed_inverse
#check Upq.Angular.Order.compressed_inverse
#print axioms Upq.Angular.Opposition.restore_tests
#check Upq.Angular.Opposition.restore_tests
#print axioms Upq.Angular.Opposition.outside
#check Upq.Angular.Opposition.outside
#print axioms Upq.Angular.Order.fused_volume
#print axioms Upq.Angular.Order.adjugate_positive
#print axioms Upq.Angular.Order.Drop.nonnegative_after
#print axioms Upq.Angular.Opposition.drop_list
#check Upq.Angular.Opposition.drop_list
#print axioms Upq.Angular.Opposition.step_both
#check Upq.Angular.Opposition.extreme_iff
#print axioms Upq.Angular.Opposition.extreme_iff
#print axioms Upq.Angular.Opposition.delete_extreme
#check Upq.Angular.Opposition.delete_extreme
#print axioms Upq.Angular.Order.first_adjoining
#print axioms Upq.Angular.Opposition.first_insert
#check Upq.Angular.Opposition.first_insert
#print axioms Upq.Angular.Opposition.insert_necessary
#check Upq.Angular.Opposition.insert_necessary
#print axioms Upq.Hermitian.Crossing.on_kernel
#print axioms Upq.Hermitian.Fusion.nonnegative
#print axioms Upq.Angular.Order.position_exchange
#print axioms Upq.Angular.Order.lemma74
#check Upq.Angular.Order.lemma74
#print axioms Upq.Angular.Order.fused_symmetry
#print axioms Upq.Angular.Space.HeadFace.sym_preimage
#print axioms Upq.Angular.Order.double_passage
#check Upq.Angular.Order.double_passage
#print axioms Upq.Angular.Order.inserted_form
#print axioms Upq.Angular.Opposition.strict_insertion
#check Upq.Angular.Opposition.strict_insertion
#print axioms Upq.Angular.Order.SplitAt.second
#print axioms Upq.Angular.Order.singular_passage
#print axioms Upq.Angular.Order.singular_radical
#check Upq.Angular.Order.singular_radical
#print axioms Upq.Hermitian.Fusion.extra_exchange
#print axioms Upq.Hermitian.Fusion.extra_solve
#print axioms Upq.Angular.Order.endpoint_decomposition
#print axioms Upq.Angular.Order.tail_radical
#print axioms Upq.Angular.Opposition.lower_point
#check Upq.Angular.Opposition.lower_point
#print axioms Upq.Angular.Opposition.reinsert
#check Upq.Angular.Opposition.reinsert
#print axioms Upq.Angular.Order.co_as_bend
#print axioms Upq.Angular.Order.mixed_exchange
#print axioms Upq.Angular.Opposition.direct_mixed
#check Upq.Angular.Opposition.direct_mixed
#check Upq.Angular.SignPredicates.criterion_of_conflict
#print axioms Upq.Angular.Order.mixed_estimate
#print axioms Upq.Angular.Order.last_contraction
#print axioms Upq.Angular.Order.last_solve
#print axioms Upq.Angular.Order.last_intertwining
#print axioms Upq.Angular.Order.last_cover
#print axioms Upq.Angular.Order.last_degree_zero
#print axioms Upq.Angular.Opposition.last_row
#check Upq.Angular.Opposition.last_row
#print axioms Upq.Angular.Opposition.delete_first
#check Upq.Angular.JointFace.direct_preimage
#print axioms Upq.Angular.JointFace.direct_preimage
#print axioms Upq.Angular.JointFace.lower_nonnegative
#check Upq.Angular.Opposition.crossing_test
#print axioms Upq.Angular.Opposition.crossing_test
#check Upq.Angular.Opposition.delete_tests
#print axioms Upq.Angular.Opposition.delete_tests
#check Upq.Angular.Opposition.delete_endpoint
#print axioms Upq.Angular.Opposition.delete_endpoint
#check Upq.Angular.list_criterion
#print axioms Upq.Angular.list_criterion
#check Upq.Datum.upper_fixed_positive
#print axioms Upq.Datum.upper_fixed_positive
#print Upq.UnitaryPair.Theorem11
#check Upq.theorem11
#print axioms Upq.theorem11
#check Upq.first_signatures
#print axioms Upq.first_signatures

/-! Weakly fair character induction -/
#print Upq.Aq.Induces
#print Upq.Aq.Presentation
#print Upq.Aq.Fair
#print Upq.Aq.Parabolic.character
#print ClassicalFPP.SectionFour.RelativeNormalizedInductionData.degree
#print ClassicalFPP.SectionFour.RelativeNormalizedInductionData.determinant
#print ClassicalFPP.SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
#print ClassicalFPP.SectionFour.RelativeNormalizedInductionData.normalizedCoinductionFunctor
#print ClassicalFPP.SectionFour.RelativeNormalizedInductionData.normalizedInflationFunctor
open CategoryTheory in
#check fun {p q : ℕ} (G : Upq.UnitaryPair p q) (J : Upq.Aq.Columns)
    (X : ClassicalFPP.Representations.{0} G.pair) ↦
  (rfl : Upq.Aq.Induces G J X =
    (∃ (P : Upq.Aq.Parabolic G J) (Z : ClassicalFPP.Representations.{0} P.pair),
      P.character Z ∧ Nonempty (X ≅
        (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z)))
#check fun {p q : ℕ} {G : Upq.UnitaryPair p q} {J : Upq.Aq.Columns}
    (P : Upq.Aq.Parabolic G J) ↦
  (P.leviPresentation : P.pair.Presentation)
#check fun {p q : ℕ} {G : Upq.UnitaryPair p q} {J : Upq.Aq.Columns}
    (P : Upq.Aq.Parabolic G J) ↦
  (P.N.ambientPresentation : P.N.ambientPair.Presentation)
#check fun {p q : ℕ} {G : Upq.UnitaryPair p q} {J : Upq.Aq.Columns}
    (P : Upq.Aq.Parabolic G J) ↦
  (P.N.parabolicPresentation : P.N.parabolicPair.Presentation)
#print axioms Upq.Aq.Realized.connected
#print axioms Upq.Aq.Realized.reductive
#print axioms Upq.Aq.Realized.ambientPresentation
#print axioms Upq.Aq.Realized.leviPresentation
#print axioms Upq.Aq.Realized.upperPresentation
#print axioms Upq.Aq.Parabolic.degree_eq
#print axioms Upq.Aq.induction_exists
#print axioms Upq.Aq.Parabolic.induction_twist
#print axioms ClassicalFPP.LieCochain.relativePairCochainTensorHomEquiv
#print axioms ClassicalFPP.LieCochain.exists_zuckermanCompactTensorCoefficient
#print axioms ClassicalFPP.GKCoordinates.finite_zuckermanDerived_compactHom
#print axioms ClassicalFPP.GKCoordinates.Presentation.conjugate_inclusion
#print axioms Upq.Aq.Parabolic.admissible
#print axioms ClassicalFPP.InductionStage.compact_embedding
#print axioms ClassicalFPP.InductionStage.isolated_multiplicity
#print axioms Upq.Aq.Parabolic.in_one_degree
#print axioms Upq.Aq.extension_exists
#print axioms Upq.Aq.CompactProduct.simultaneous_density
#print Upq.Compact.Intertwines
#print Upq.LowerMap
#print Upq.Angular.Space.intertwiners
#print axioms Upq.Angular.Space.simultaneous_map
#print axioms Upq.Angular.Space.Rational.riesz_intertwiner
#print axioms Upq.Picture.Represents.precomp
#print axioms Upq.Aq.trace_ext
#print axioms Upq.LowerMap.isotype
#print axioms Upq.Aq.Coeff.Change.transport
#print axioms Upq.Aq.simple
#print axioms Upq.Aq.recognize
#print axioms Upq.Aq.Presentation.unitary
#print axioms Upq.Aq.Parabolic.determinant
#print axioms ClassicalFPP.SectionFour.lowerCartanProjection_spec
#print axioms Upq.Aq.Central.row_iff
#print axioms Upq.Aq.Spectrum.unique
#print axioms Upq.Aq.Parabolic.derived_character
#print axioms Upq.Aq.Parabolic.spectrum
#print axioms Upq.Aq.Induces.spectrum
#print axioms Upq.Aq.ExtendsBy.spectrum
#print axioms Upq.Aq.Parabolic.lift_exists
#print axioms Upq.Aq.Parabolic.negativeGrading
#print axioms Upq.Aq.Relative.ProductCoordinates.minimum
#print axioms Upq.Aq.Relative.ProductCoordinates.detected
#print axioms Upq.Aq.Relative.ProductCoordinates.vanish
#print axioms Upq.Aq.Relative.ProductCoordinates.bijective
#print axioms Upq.Aq.upper_outside
#check Upq.Aq.UpperExtension.coefficients
#print axioms Upq.Aq.UpperExtension.coefficients
#print axioms Upq.Aq.upper_list
#print axioms Upq.Aq.Exchange.same
#print axioms Upq.Aq.Fusion.same
#print axioms Upq.Aq.Pf.Least.divisible
#print axioms Upq.Aq.Pf.TensorLaw.step
#check Upq.Aq.Pf.TorusFormula.matchings
#print axioms Upq.Aq.Pf.TorusFormula.matchings
#print axioms Upq.Aq.Pf.testFormula
#print axioms Upq.Aq.Pf.criterion
#print axioms Upq.Aq.Pf.Criterion.theorem13
#print axioms Upq.Aq.recover
#print axioms Upq.Aq.reduction

/-! Levi characters and real structures -/
#print axioms Upq.Aq.Parabolic.theta_stable
#print axioms Upq.Aq.Parabolic.opposite_real
#print axioms Upq.Aq.Parabolic.shifted_trace
#print axioms Upq.Aq.Parabolic.dominance_iff
#print axioms Upq.Aq.Parabolic.unitary
#print axioms Upq.Aq.Parabolic.character_exists
#print axioms Upq.Aq.Parabolic.weakDominance_iff
#print axioms Upq.Aq.Parabolic.unitary_line
#print axioms Upq.Aq.presentation_iff_characters
#print axioms Upq.Aq.Parabolic.cochain
#print axioms Upq.Aq.Parabolic.occurs_compact
#print axioms Upq.Aq.borelWeil
#print axioms Upq.Aq.merge_compact

/-! Normalized induction in stages -/
#print axioms Upq.Aq.admissible_iff_mediocre
#print axioms Upq.Aq.Nest.Segment.Agrees.characters
#print axioms Upq.Aq.Nest.Segment.Agrees.compatible
#print axioms Upq.Aq.Nest.Segment.stages
#print axioms Upq.Aq.consecutive
#print axioms Upq.Aq.DetPower.derived_twist
#print axioms Upq.Aq.det_twist
#print axioms Upq.Aq.ChangeSign.interchange

/-! Relative cohomology and admissibility -/
#print axioms Upq.Aq.UpperFactor.comparison
#print axioms Upq.Aq.SplitPair.acyclic
#print axioms Upq.Aq.Invariant.cohomology
#print axioms Upq.Aq.Relative.upperCohomology
#print axioms Upq.Aq.Multiplicities.coinduced
#print axioms Upq.Aq.UpperExtension.admissible
#print axioms Upq.Aq.Relative.ProductCoordinates.admissible
#print axioms Upq.Aq.lowest_range
#print axioms Upq.Aq.Correspondence.normalized_form
#print axioms Upq.Aq.Multiplicities.cyclic_factor
#print axioms Upq.Aq.upper_factor

/-! Separated exterior characters -/
#print axioms Upq.Aq.Relative.ProductCoordinates.irreducible
#print axioms Upq.Aq.Relative.ProductCoordinates.harishChandra
#print axioms Upq.Aq.Relative.ProductCoordinates.restrict_real
#print axioms Upq.Aq.Relative.ProductCoordinates.product_unitary
#print axioms Upq.Aq.Relative.ProductCoordinates.goodRange
#print axioms Upq.Aq.LowerExtension.good_range
#print axioms Upq.Aq.Parabolic.compact_inequality
#print axioms Upq.Aq.Induces.support

/-! Block parameters and recovery -/
#check fun {p q : ℕ} (G : Upq.UnitaryPair p q) (X : ClassicalFPP.Representations.{0} G.pair)
    (d : ClassicalFPP.UnitaryBlockDatum p q) ↦
  (rfl : G.coords.InInducedSeries d X =
    (∃ (B E : Type) (hB : CommRing B) (hE : CommRing E)
      (hBH : @HopfAlgebra ℂ B _ hB.toSemiring) (hEH : @HopfAlgebra ℂ E _ hE.toSemiring),
      letI := hB
      letI := hE
      letI := hBH
      letI := hEH
      ∃ Q : G.coords.BlockInductionCoordinates d B E, Q.Selects X))

#print axioms Upq.Aq.Blocks.valid
#print axioms Upq.Aq.Blocks.coordinates
#print axioms Upq.Aq.Blocks.prescribed
#print axioms Upq.Aq.Blocks.Labels.prescribed_type
#print ClassicalFPP.Representations.IsSubquotient
#print axioms Upq.Aq.quotient_of_generating_type
#print axioms ClassicalFPP.SectionThree.nonempty_iso_of_irreducible_subquotient
#print axioms Upq.Aq.Blocks.determinant_labels
#print axioms Upq.Aq.Blocks.partition_data
#print axioms Upq.Aq.Blocks.cancel_common

/-! Polynomial invariants and principal series -/
#print axioms Upq.Invariant.schur_weyl
#print axioms Upq.External.traceGenerators
#print axioms Upq.External.contractionGenerators
#print axioms Upq.Aq.BlockInduction.dominates
#print axioms Upq.Datum.block_inequalities
#print axioms Upq.UnitaryPair.Flag.minimum
#print axioms Upq.UnitaryPair.Flag.lowest_quotients
#print axioms Upq.Aq.External.labels
#print axioms Upq.Aq.Blocks.Labels.extend
#print axioms Upq.Aq.large_flag

/-! Compact multiplicities and the two rectangular spaces -/

/-! The Weyl formula, the Cauchy decomposition and induction in stages -/
#print axioms Upq.Aq.Rectangular.cauchy
#print axioms Upq.CompactCharacter.weyl
#print axioms Upq.Aq.Pf.Refine.dual_weyl
#print axioms Upq.Aq.Nest.Compatible.comparison
#print axioms Upq.Aq.Nest.Compatible.concentrated
#print axioms Upq.Aq.External.inductionInStages
#print axioms Upq.Aq.Blattner.EulerPairing.blattner
#print axioms Upq.Aq.Rectangles.Adjacent.fit_iff
#print axioms Upq.Aq.Rectangles.Adjacent.pairing
#print axioms Upq.Aq.Rectangles.Frame.sole
#print axioms Upq.Aq.Rectangles.Frame.shared
#print axioms Upq.Aq.Rectangles.Frame.global
#print axioms Upq.Aq.Rectangles.Frame.pairing
#print axioms Upq.Aq.Cauchy.euler
#print axioms Upq.Aq.Two.signed
#print axioms Upq.Aq.Two.sum_eq
#print axioms Upq.Aq.two_rectangles

/-! Exterior powers and Euler induction -/
#print axioms Upq.Aq.Pf.Series.quotient
#print axioms Upq.Aq.Pf.Series.simple
#print axioms Upq.Aq.Pf.EulerClass.middle
#print axioms Upq.Aq.Pf.Supported.cut_eq
#print axioms Upq.Aq.Pf.Exterior.positive
#print axioms Upq.Aq.Pf.Exterior.selected
#print axioms Upq.Aq.Pf.LeviInduction.selected
#print axioms Upq.Aq.Pf.LeviInduction.middle
#print axioms Upq.Aq.Pf.Family.tensor_law
#print axioms Upq.Aq.Pf.ExteriorStep.project
#print axioms Upq.Aq.Exchange.step

/-! Induction from an isotropic parabolic -/
#print axioms Upq.Aq.Pf.finite_principal
#print axioms Upq.Aq.Pf.tensor_series
#print axioms Upq.Aq.Pf.WeylTensor.exteriorOperation
#print axioms Upq.Aq.Pf.finite_tests
#print axioms Upq.Aq.Pf.spectral_length
#print axioms Upq.Aq.Pf.WeylTensor.induction_bound
#print axioms Upq.Aq.Pf.WeylTensor.euler_extension
#print axioms Upq.Aq.Pf.WeylTensor.finite_euler
#print axioms Upq.Aq.Pf.WeylTensor.Constituents.unique
#print axioms Upq.Aq.Pf.Matching.induced
#print axioms Upq.Aq.Pf.WeylTensor.FiniteInduction.invariant
#print axioms Upq.Aq.Pf.WeylTensor.FiniteInduction.expansion
#print axioms Upq.Aq.Pf.WeylTensor.FiniteInduction.operation
#print axioms Upq.Aq.Pf.External.cohomologicalEuler
#print axioms Upq.Aq.Pf.Isotropic.Realized.all
#print axioms Upq.Aq.Pf.External.principalSeries
#print axioms Upq.Aq.Pf.Isotropic.Induced.spectrum
#print axioms Upq.Aq.Pf.Isotropic.Induced.series
#print axioms Upq.Aq.Pf.Isotropic.Induced.frobenius
#print axioms Upq.Aq.Pf.Isotropic.SimpleInduction.exterior
#print axioms Upq.Aq.Pf.Isotropic.PrincipalSeries.induction
#print axioms Upq.Aq.Pf.Isotropic.necessary
#print axioms Upq.Aq.Pf.Isotropic.Induction.tensor_law
#print axioms Upq.Aq.Pf.Isotropic.Induction.principal

/-! From the external induction theorems to the compact formulas -/
#print axioms Upq.Aq.Blocks.centered_of_lowest
#print axioms Upq.Aq.External.blattnerCauchy
#print axioms Upq.Aq.Pf.External.compactCharacter
#print axioms Upq.Aq.Pf.Refine.FiniteBlattner.formula
#print axioms Upq.Aq.Pf.Refine.rootPartition_stable
#print axioms Upq.Aq.Pf.Refine.weyl_basis
#print axioms Upq.Aq.Pf.WeylTensor.EulerOperation.induction
#print axioms Upq.Aq.Pf.WeylTensor.EulerOperation.spectrum
#print axioms Upq.Aq.Pf.WeylTensor.basis_representation
#print axioms Upq.Aq.Pf.WeylTensor.euler_exact
#print axioms Upq.Aq.Pf.formulas
#print axioms Upq.CompactCharacter.levi_denominator
#print axioms Upq.Datum.lowest_unique
#print axioms Upq.Datum.principal_series
#print axioms Upq.External.adjacentFlags
#print axioms Upq.Aq.Blocks.Inner.contents
#print axioms Upq.Aq.Blocks.Inner.bottom
#print axioms Upq.Aq.Blocks.residual_zero
#print axioms Upq.Aq.Blocks.trivial_residual
#print axioms Upq.Aq.Pf.Isotropic.Induced.reindex
#print axioms Upq.Aq.Pf.Isotropic.average_action
#print axioms Upq.Aq.Pf.Isotropic.opposite
#print axioms Upq.Aq.Pf.Isotropic.Induced.averaged
#print axioms Upq.Aq.Pf.Isotropic.Induced.family
#print axioms Upq.Aq.Pf.Isotropic.Induced.family_opposite
#print axioms Upq.Aq.Pf.Isotropic.Induced.picture
#print axioms Upq.External.compactModel
#print axioms Upq.Oscillator.Gaussian.recurrence
#print axioms Upq.Oscillator.Gaussian.diagonal
#print axioms Upq.Oscillator.Gaussian.off_diagonal
#print axioms Upq.Oscillator.Gaussian.bound
#print axioms Upq.Oscillator.Grid.estimate_product
#print axioms Upq.Oscillator.Grid.extend_product
#print axioms Upq.Oscillator.Stage.Coordinates.Bargmann.factors
#print axioms Upq.Cartan.upper_lower
#print axioms Upq.Cartan.graph_unitary
#print axioms Upq.Cartan.kernel_unitary
#print axioms Upq.Cartan.Lift.cancel
#print axioms Upq.Cartan.correction_integral
#print axioms Upq.Cartan.correction_pair
#print axioms Upq.Angular.complexCharacter_injective
#print axioms Upq.Angular.split_value
#print axioms Upq.Angular.compact_value
#print axioms Upq.Aq.Blocks.Lowest.injective
#print axioms Upq.Aq.Blocks.Residual.blocks
#print axioms Upq.Aq.Blocks.characters_iff
#print axioms Upq.Aq.Blocks.langlands_iff
#print axioms Upq.Aq.Blocks.langlands_orientations
#print axioms Upq.Aq.Pf.Isotropic.Fibre.complex_characters
#print axioms Upq.Aq.Pf.Isotropic.Fibre.differential_principal
#print axioms Upq.FactorEvaluation.injective
#print axioms Upq.Aq.Blocks.Multiplicity.faithful
#print axioms Upq.Aq.Blocks.Multiplicity.onto
#print axioms Upq.Aq.Blocks.Contains.tensor
#print axioms Upq.WeakStandards.minimal
#print axioms Upq.Aq.Pf.Isotropic.hc_image
#print axioms Upq.Aq.Pf.Isotropic.hc_tensor
#print axioms Upq.Aq.Pf.Isotropic.InitialLines.exists_line
#print axioms Upq.Aq.Pf.Isotropic.InitialLines.translate
#print axioms Upq.Aq.Pf.Isotropic.InitialLines.step_action
#print axioms Upq.Aq.Pf.Isotropic.InitialLines.descend
#print axioms Upq.Aq.Pf.Isotropic.InitialLines.staircase
#print axioms Upq.Aq.Pf.Isotropic.InitialLines.lift
#print axioms Upq.Aq.Pf.Isotropic.InitialLines.realize
#print axioms Upq.Oscillator.Gaussian.moment
#print axioms Upq.Oscillator.Stage.Coordinates.extension
#print axioms Upq.External.principal_induction
#print axioms Upq.External.minimalInduction
#print axioms Upq.Oscillator.Grid.adjoint_X
#print axioms Upq.Oscillator.Grid.harmonic_degree
#print axioms Upq.Oscillator.Grid.mixed_zero
#print axioms Upq.Oscillator.Grid.generate
#print axioms Upq.Oscillator.Joint.Polynomial.generated
#print axioms Upq.Oscillator.Joint.Polynomial.source_generation
#print axioms Upq.Oscillator.Realization.generation
#print axioms Upq.Aq.DetPower.line_hc
#print axioms Upq.Aq.DetPower.entry_line
#print axioms Upq.Aq.DetPower.line_spectrum
#print axioms Upq.Aq.Blocks.determinant_unique
#print axioms Upq.Oscillator.uniform_seminorm
#print axioms Upq.Oscillator.Globalization.growth
#print axioms Upq.Oscillator.Globalization.derivative
#print axioms Upq.Cartan.kernel_inverse
#print axioms Upq.Cartan.continuous_kernel
#print axioms Upq.Cartan.correction_inverse
#print axioms Upq.Oscillator.Grid.continuous_form
#print axioms Upq.Oscillator.Grid.symmetry_form
#print axioms Upq.Oscillator.Grid.col_counts
#print axioms Upq.Oscillator.Tensor.product_derivative
#print axioms Upq.Oscillator.Tensor.product_adjoint
#print axioms Upq.Oscillator.Joint.Polynomial.bargmann
#print axioms Upq.Oscillator.Joint.tensor
#print axioms Upq.Oscillator.Grid.form
#print axioms Upq.Oscillator.Joint.Polynomial.poly
#print axioms Upq.Oscillator.Joint.Polynomial.stage
#print axioms Upq.Aq.Blocks.determinant_module
#print axioms Upq.UnitaryPair.generated_of_finite
#print axioms Upq.UnitaryPair.admissible_of_highest
#print axioms Upq.Oscillator.Stage.Actions.eval_total
#print axioms Upq.Oscillator.Stage.Actions.admissible
#print axioms Upq.Oscillator.Stage.Actions.howe
#print axioms Upq.Oscillator.Stage.Actions.finite_generation
#print axioms Upq.Oscillator.Joint.Polynomial.generatesSource
#print axioms Upq.Oscillator.Realization.harishChandra
#print axioms Upq.Cartan.det_derivative
#print axioms Upq.Cartan.Tangent.correction
#print axioms Upq.Oscillator.Grid.covariant
#print axioms Upq.Oscillator.Grid.Covariant.zero
#print axioms Upq.Oscillator.Grid.SmoothAt.derived
#print axioms Upq.Oscillator.Grid.vac_sum
#print axioms Upq.Oscillator.Joint.Polynomial.invariant
#print axioms Upq.Oscillator.Joint.Polynomial.derivative
#print axioms Upq.Oscillator.Joint.Polynomial.infinitesimal
#print axioms Upq.Cartan.rotations_compact
#print axioms Upq.Cartan.probability_symmetric
#print axioms Upq.Cartan.hyperbolic_mul
#print axioms Upq.Cartan.cartan_conjugate
#print axioms Upq.Cartan.cartan_inv
#print axioms Upq.Cartan.continuous_cartan
#print axioms Upq.Cartan.preserve_radial
#print axioms Upq.Cartan.polar_inverse
#print axioms Upq.Cartan.ofPolarMeasure
#print axioms Upq.RealCoroot.root
#print axioms Upq.RealCoroot.pairing
#print axioms Upq.RealCoroot.sign
#print axioms Upq.RealCoroot.regular_iff
#print axioms Upq.Decomposition.induce
#print axioms Upq.WeakStandards.compact
#print axioms Upq.WeakStandards.nonzero
#print axioms Upq.WeakStandards.langlands
#print axioms Upq.WeakStandards.schmid
#print axioms Upq.UnitaryPair.Flag.quotient_lowest
#print axioms Upq.Aq.Vogan.Data.Standard.valid
#print axioms Upq.Aq.Vogan.Data.Standard.weight_eq
#print axioms Upq.Aq.Vogan.Data.Standard.line_iff
#print axioms Upq.Aq.Vogan.Data.Standard.selects_iff
#print axioms Upq.Aq.Vogan.Data.recover
#print axioms Upq.Aq.Vogan.Data.negative_spectrum
#print axioms Upq.Aq.Vogan.Data.restrict_character
#print axioms Upq.Aq.Vogan.Data.Principal.scalar
#print axioms Upq.Aq.BlockInduction.inflation_iso
#print axioms Upq.Aq.BlockInduction.middle
#print axioms Upq.Aq.Pf.Composition.euler
#print axioms Upq.Aq.Pf.EulerClass.subquotient_iff
#print axioms Upq.Aq.Vogan.Data.prescribed
#print axioms Upq.Aq.Blocks.Factors.subquotient
#print axioms Upq.Aq.BlockInduction.normalized
#print axioms Upq.Aq.Vogan.Data.change
#print axioms Upq.Aq.External.classification
#print axioms Upq.Aq.Vogan.Data.Standard.axes
#print axioms Upq.Aq.Vogan.Data.Standard.residual
#print axioms Upq.Aq.Vogan.Data.Standard.dominant
#print axioms Upq.Aq.Vogan.Data.same_cell
#print axioms Upq.Aq.Vogan.Data.Standard.refinement
#print axioms Upq.Aq.Vogan.Data.Standard.coordinates
#print axioms Upq.Aq.Vogan.Data.Standard.match_parameter
#print axioms Upq.Aq.Vogan.Data.trace_shift
#print axioms Upq.Aq.Vogan.Data.fine_weights
#print axioms Upq.Aq.Vogan.Data.restriction
#print axioms Upq.Aq.Blocks.Factors.positive
#print axioms Upq.Aq.Blocks.Factors.restricted
#print axioms Upq.Aq.Blocks.Factors.shifted
#print axioms Upq.Aq.Blocks.Factors.Full.highest
#print axioms Upq.Aq.Pf.derived_mono
#print axioms Upq.Aq.Parabolic.exact_maps
#print axioms Upq.Aq.Parabolic.subquotient
#print axioms Upq.Aq.Pf.Series.in_both
#print axioms Upq.Aq.Vogan.Data.degree_add
#print axioms Upq.Aq.Operators.tensor_exact
#print axioms Upq.Aq.Blocks.Factors.tensor_simple
#print axioms Upq.Aq.Blocks.Factors.tensor_length
#print axioms Upq.Aq.Blocks.Factors.Product.character
#print axioms Upq.Aq.Blocks.Factors.WeaklyGood.subquotient
#print axioms Upq.Aq.Vogan.Data.refined_trace
#print axioms Upq.Aq.Vogan.Data.adjusted_eq
#print axioms Upq.Aq.Vogan.Data.adjusted_pair
#print axioms Upq.Aq.Vogan.Data.Standard.inner_order
#print axioms Upq.Aq.Vogan.Data.Standard.adjusted_fixed
#print axioms Upq.Aq.Vogan.Data.Standard.refined_degree
#print axioms Upq.Aq.Vogan.Data.Matches.comparison
#print axioms Upq.Aq.Vogan.Data.Standard.finite_series
#print axioms Upq.Aq.Vogan.Data.Standard.real_series
#print axioms Upq.Aq.External.realInduction
#print axioms Upq.Aq.Blocks.Factors.good_product
#print axioms Upq.Aq.Blocks.Factors.induce_type
#print axioms Upq.Aq.Blocks.Factors.select
#print axioms Upq.Aq.External.inductionOfConstituents
#print axioms Upq.Aq.BlockInduction.necessary
#print axioms Upq.Aq.Vogan.Data.Row.bound
#print axioms Upq.Aq.Vogan.Data.Standard.cost_le
#print axioms Upq.Aq.Vogan.Data.Standard.series_cost
#print axioms Upq.Aq.Vogan.Data.Standard.lowest
#print axioms Upq.Aq.Vogan.Data.central_coefficient
#print axioms Upq.Aq.Vogan.Data.Principal.central
#print axioms Upq.Aq.Vogan.Data.Standard.series_character
#print axioms Upq.Aq.Vogan.Data.Standard.negative_character
#print axioms Upq.Aq.Vogan.Data.Cartan.quasisplit
#print axioms Upq.Aq.Vogan.Data.CompactRows.Fine.characters
#print axioms Upq.Aq.Vogan.Data.Extends.series
#print axioms Upq.Aq.Vogan.Data.CompactRows.Fine.standard
#print axioms Upq.Aq.Highest.of_relation
#print axioms Upq.Aq.Highest.intertwiner
#print axioms Upq.Aq.Highest.rational
#print axioms Upq.Aq.Parabolic.in_highest_degree
#print axioms Upq.Aq.Parabolic.compactVolume
#print axioms Upq.Aq.Parabolic.compact_plus_noncompact
#print axioms Upq.Aq.Parabolic.grading_scalar
#print axioms Upq.Aq.Parabolic.central_degree
#print axioms Upq.Aq.Parabolic.extremal
#print axioms Upq.Aq.Parabolic.occurrence
#print axioms Upq.Aq.Parabolic.triangular_spans
#print axioms Upq.Aq.Rows.reordered_highest
#print axioms Upq.Aq.Blocks.Factors.Shifted.order
#print axioms Upq.Aq.Blocks.Factors.OrderedShift.highest
#print axioms Upq.Aq.Blocks.Factors.Shifted.occurs
#print axioms Upq.External.flag
#print axioms Upq.UnitaryPair.Flag.lowest_iff

/-! Compact characters and the Weyl numerator -/
#print axioms Upq.Aq.Pf.CompactWeights.triangular
#print axioms Upq.Aq.Pf.Laurent.coefficients
#print axioms Upq.Aq.Pf.Contours.pairing
#print axioms Upq.Aq.Pf.Contours.torus_formula
#print axioms Upq.Aq.Pf.Refine.cancel
#print axioms Upq.Aq.Pf.Refine.refined
#print axioms Upq.Aq.Pf.Refine.Formula.refine
#print axioms Upq.Aq.Pf.Refine.euler
#print axioms Upq.Aq.Pf.Annulus.expansion
#print axioms Upq.Aq.Pf.Annulus.average
#print axioms Upq.Aq.Pf.Annulus.radii
#print axioms Upq.Aq.Pf.Refine.longest
#print axioms Upq.Aq.Pf.Refine.shifted_denominator
#print axioms Upq.Aq.Pf.Refine.integrate_eq
#print axioms Upq.Aq.Pf.Refine.evaluation
#print axioms Upq.Aq.Pf.Refine.compact_eq
#print axioms Upq.Aq.Pf.Refine.TraceFormula.euler

/-! The oscillator and the two real intertwining operators -/
#print axioms Upq.Angular.Transposition.adjacent
#print axioms Upq.Angular.Cone.reflection
#print axioms Upq.Picture.CompactModel.cone
#print axioms Upq.Picture.CompactModel.plane
#print axioms Upq.Oscillator.Tensor.integrable
#print axioms Upq.Oscillator.Tensor.annihilates
#print axioms Upq.Oscillator.Stage.tensorPairing
#print axioms Upq.Oscillator.Stage.Actions.reciprocity
#print axioms Upq.Oscillator.Stage.Actions.schur
#print axioms Upq.Oscillator.Stage.Actions.seeSaw
#print axioms Upq.Oscillator.Stage.Actions.duality
#print axioms Upq.Oscillator.Central.shift
#print axioms Upq.Oscillator.Stage.character
#print axioms Upq.Oscillator.Stage.Coordinates.fits
#print axioms Upq.Oscillator.Stage.Coordinates.cauchy
#print axioms Upq.Oscillator.Stage.Coordinates.lower
#print axioms Upq.Oscillator.Stage.Coordinates.Factors.bounded
#print axioms Upq.Oscillator.Stage.ColumnsExtension.Lift.added
#print axioms Upq.External.ordinaryFock

/-! Block recovery and real induction -/
#print axioms Upq.Aq.Blocks.three_restrictions
#print axioms Upq.Aq.Blocks.parameter_iff
#print axioms Upq.Aq.External.separatedPartition
#print axioms Upq.Aq.External.langlands
#print axioms Upq.Aq.External.methodII
#print axioms Upq.External.standardGeneration
#print axioms Upq.WeakStandards.survives
#print axioms Upq.Aq.Blocks.Valid.ordered
#print axioms Upq.Aq.Blocks.Restricts.inner
#print axioms Upq.Aq.Blocks.ordered_parameter_iff
#print axioms Upq.Aq.Blocks.split_slots
#print axioms Upq.Aq.Pf.Isotropic.Chamber.typeL
#print axioms Upq.UnitaryPair.Flag.reorder
#print axioms Upq.UnitaryPair.Flag.ties
#print axioms Upq.Aq.External.consecutiveInduction

/-! Lemma 30.1 and properties of character induction -/
#print axioms Upq.Aq.Cauchy.symmetric
#print axioms Upq.Aq.Cauchy.unit_types
#print axioms Upq.Aq.Cauchy.window_multiplicity
#print axioms Upq.Aq.Cauchy.Labels.exact_multiplicity
#check Upq.Aq.lemma301
#print axioms Upq.Aq.lemma301
#print axioms Upq.Aq.Parabolic.weakly_fair_unitary
#print axioms Upq.Aq.Presentation.properties

/-! Theorem 1.3 and Corollary 1.4 -/
#print Upq.UnitaryPair.Theorem13
#check Upq.theorem13
#print axioms Upq.theorem13
#check Upq.weakly_fair_characters
#print axioms Upq.weakly_fair_characters
#check Upq.theorem13_explicit
#print axioms Upq.theorem13_explicit
#check Upq.theorem13_degree
#print axioms Upq.theorem13_degree
#check Upq.theorem13_roots
#print axioms Upq.theorem13_roots
#check Upq.theorem13_characters
#print axioms Upq.theorem13_characters
#check Upq.theorem13_spectrum
#print axioms Upq.theorem13_spectrum
#check Upq.theorem13_image
#print axioms Upq.theorem13_image
#check Upq.corollary14
#print axioms Upq.corollary14
