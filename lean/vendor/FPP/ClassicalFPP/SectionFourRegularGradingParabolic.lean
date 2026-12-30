import ClassicalFPP.SectionFourCoarseContentParabolic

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

/-- The original graded parabolic for an arbitrary regular real Cartan parameter. -/
def originalRegularGradingParabolic (v : Fin n → ℝ)
    (hreg : Function.Injective (nativeSignedDiagonal (fun i ↦ (v i : ℂ))))
    (s : Fin n → ℝ) (hs : s ≠ 0)
    (hadapt : ∀ α : (originalNativeFullCartan n).root,
      (originalNativeFullPositiveCartan n v hreg).rootBase.IsPos α →
        0 ≤ (α.1 (originalNativeFullCartanParameter n s)).re) :
    ProperThetaStableParabolic (P) (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s) where
  C := originalNativeFullPositiveCartan n v hreg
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


/-- Taking the signs of a regular Cartan parameter preserves nonnegativity
on its positive roots. Positive rescaling preserves this adaptedness. -/
theorem originalRegularGrading_sign_adapted (v : Fin n → ℝ)
    (hreg : Function.Injective (nativeSignedDiagonal (fun i ↦ (v i : ℂ))))
    (a : ℝ) (ha : 0 < a) (s : Fin n → ℝ) (hs : s = a • signContentGrading v)
    (α : (originalNativeFullCartan n).root)
    (hα : (originalNativeFullPositiveCartan n v hreg).rootBase.IsPos α) :
    0 ≤ (α.1 (originalNativeFullCartanParameter n s)).re := by
  have hpos := ((originalNativeFullPositiveCartan n v hreg).rootBase_isPos_iff α).mp hα
  change 0 < (α.1 (originalNativeFullCartanParameter n v)).re at hpos
  have hsign := signContentGrading_root_nonnegative n v α hpos.le
  obtain ⟨p, q, _, he⟩ := originalNativeFull_root_real_coordinates n α
  rw [he] at hsign ⊢
  have hscale (r : Fin n ⊕ Fin n) :
      signedRealDiagonal s r = a * signedRealDiagonal (signContentGrading v) r := by
    rw [hs]
    cases r <;> simp [signedRealDiagonal, Pi.smul_apply, smul_eq_mul]
  rw [hscale, hscale, ← mul_sub]
  exact mul_nonneg ha.le hsign

end ClassicalFPP.SectionFour
