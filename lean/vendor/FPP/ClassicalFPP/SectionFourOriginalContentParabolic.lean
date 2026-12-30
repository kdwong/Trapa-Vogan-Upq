import ClassicalFPP.SectionFourOriginalGradedCompact

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n

/-- The actual proper theta-stable parabolic attached to the original
lowest compact weight. Its compact Levi is the original algebraic
stabilizer of the signed-content grading, with its actual tangent and
restricted original rational actions. -/
def originalContentParabolic (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) :
    ProperThetaStableParabolic (P)
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)) where
  C := originalLowestPositiveCartan n μ hμ
  grading := originalNativeFullCartanParameter n (signedContent μ)
  imaginary_compact := ⟨originalRealCompactRotation n (signedContent μ), rfl⟩
  grading_real α := originalNativeFull_root_grading_real n α (signedContent μ)
  adapted α hα := originalContentGrading_adapted n μ hμ α hα
  q := originalGradedParabolic n (signedContent μ)
  l := originalGradedLevi n (signedContent μ)
  parabolic_space := originalGradedParabolic_root_space n (signedContent μ)
  levi_space := originalGradedLevi_root_space n (signedContent μ)
  proper := originalGradedParabolic_proper n (signedContent μ) hc
  theta_stable := originalGradedParabolic_theta_stable n (signedContent μ)
  cartan_le_levi := originalFullCartan_le_gradedLevi n (signedContent μ)
  levi_le_parabolic := originalGradedLevi_le_parabolic n (signedContent μ)
  projection := originalGradedLeviProjection n (signedContent μ)
  projection_levis := originalGradedLeviProjection_levis n (signedContent μ)
  projection_kernel := originalGradedLeviProjection_kernel n (signedContent μ)
  restriction := compactLeviComplexRestriction n (signedContent μ)
  restriction_surjective := compactLeviComplexRestriction_surjective n (signedContent μ)
  restriction_kernel := compactLeviComplexRestriction_kernel n (signedContent μ)
  compactInclusion := coordinateTangentMap (compactLeviComplexRestriction n (signedContent μ))
  compact_differential D :=
    coordinateTangentMap_functional (compactLeviComplexRestriction n (signedContent μ)) D
  ambientPair := originalCompactLeviAmbientPair n (signedContent μ)
  parabolicPair := originalGradedParabolicPair n (signedContent μ)
  leviPair := originalGradedLeviPair n (signedContent μ)
  ambient_inclusion := rfl
  ambient_adjoint := rfl
  parabolic_inclusion := originalGradedParabolicPair_inclusion n (signedContent μ)
  levi_inclusion := originalGradedLeviPair_inclusion n (signedContent μ)
  parabolic_adjoint := originalGradedParabolicPair_adjoint n (signedContent μ)
  levi_adjoint := originalGradedLeviPair_adjoint n (signedContent μ)
  radicalCoaction := originalGradedRadicalCoaction n (signedContent μ)
  radical_adjoint := originalGradedRadicalCoaction_adjoint n (signedContent μ)
  radicalAction := originalGradedRadicalAction n (signedContent μ)
  radical_lie := originalGradedRadicalAction_lie n (signedContent μ)

theorem originalContentParabolic_grading (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) :
    ((originalContentParabolic n μ hμ hc).grading :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = originalContentGrading μ := rfl

theorem originalContentParabolic_levi (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) :
    (originalContentParabolic n μ hμ hc).l = originalRotationLeviLie n (signedContent μ) := rfl

theorem exists_original_content_parabolic (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) :
    ∃ Q : ProperThetaStableParabolic (P)
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)),
      (Q.grading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = originalContentGrading μ ∧
      Q.C = originalLowestPositiveCartan n μ hμ ∧
      Q.q = originalGradedParabolic n (signedContent μ) ∧
      Q.l = originalRotationLeviLie n (signedContent μ) :=
  ⟨originalContentParabolic n μ hμ hc, rfl, rfl, rfl, rfl⟩

end ClassicalFPP.SectionFour
