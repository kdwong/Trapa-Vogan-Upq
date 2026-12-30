import ClassicalFPP.SectionFourOriginalGradedCompact
import ClassicalFPP.SectionFourCoarseContentGrading
import ClassicalFPP.SectionFourOriginalPositiveCharacters

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n

/-- The original graded parabolic for any nonzero grading adapted to the
positive Cartan of the prescribed lowest compact weight. -/
def originalAdaptedGradingParabolic (μ : Fin n → ℤ) (hμ : Antitone μ)
    (s : Fin n → ℝ) (hs : s ≠ 0)
    (hadapt : ∀ α : (originalNativeFullCartan n).root,
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
        0 ≤ (α.1 (originalNativeFullCartanParameter n s)).re) :
    ProperThetaStableParabolic (P) (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s) where
  C := originalLowestPositiveCartan n μ hμ
  grading := originalNativeFullCartanParameter n s
  imaginary_compact := ⟨originalRealCompactRotation n s, rfl⟩
  grading_real α := originalNativeFull_root_grading_real n α s
  adapted := hadapt
  q := originalGradedParabolic n s
  l := originalGradedLevi n s
  parabolic_space := originalGradedParabolic_root_space n s
  levi_space := originalGradedLevi_root_space n s
  proper := originalGradedParabolic_proper n s hs
  theta_stable := originalGradedParabolic_theta_stable n s
  cartan_le_levi := originalFullCartan_le_gradedLevi n s
  levi_le_parabolic := originalGradedLevi_le_parabolic n s
  projection := originalGradedLeviProjection n s
  projection_levis := originalGradedLeviProjection_levis n s
  projection_kernel := originalGradedLeviProjection_kernel n s
  restriction := compactLeviComplexRestriction n s
  restriction_surjective := compactLeviComplexRestriction_surjective n s
  restriction_kernel := compactLeviComplexRestriction_kernel n s
  compactInclusion := coordinateTangentMap (compactLeviComplexRestriction n s)
  compact_differential D := coordinateTangentMap_functional (compactLeviComplexRestriction n s) D
  ambientPair := originalCompactLeviAmbientPair n s
  parabolicPair := originalGradedParabolicPair n s
  leviPair := originalGradedLeviPair n s
  ambient_inclusion := rfl
  ambient_adjoint := rfl
  parabolic_inclusion := originalGradedParabolicPair_inclusion n s
  levi_inclusion := originalGradedLeviPair_inclusion n s
  parabolic_adjoint := originalGradedParabolicPair_adjoint n s
  levi_adjoint := originalGradedLeviPair_adjoint n s
  radicalCoaction := originalGradedRadicalCoaction n s
  radical_adjoint := originalGradedRadicalCoaction_adjoint n s
  radicalAction := originalGradedRadicalAction n s
  radical_lie := originalGradedRadicalAction_lie n s

/-- The coarse Levi has one unitary factor containing every nonzero
signed-content level and the unchanged zero-content symplectic factor. -/
def coarseContentParabolic (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0) :=
  originalAdaptedGradingParabolic n μ hμ (signContentGrading (signedContent μ))
    (signContentGrading_ne_zero _ hc) (originalCoarseContentGrading_adapted n μ hμ)

theorem coarseContentParabolic_compact_positive (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) :
    positiveRootSubalgebra (originalNativeCompactCartan n)
        (originalNativeCompactWeightData n).positiveElement ≤
      (coarseContentParabolic n μ hμ hc).q.comap (P).k.incl := by
  intro X hX
  exact originalGradedParabolic_le_signContent n (signedContent μ)
    (original_compact_positive_le_parabolic n μ hμ hX)

end ClassicalFPP.SectionFour
