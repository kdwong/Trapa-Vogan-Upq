import ClassicalFPP.SectionFourOriginalCompactPositiveCriterion
import ClassicalFPP.SectionFourOriginalProductHighestAssembly

/-! The reverse native highest-vector criterion for the actual original Levi. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct BigOperators

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The actual compact Levi tangent determines its ambient compact element. -/
def originalLeviCompactTangent (c : Fin n → ℝ)
    (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)) :
    (originalSymplecticCartanPair n).k :=
  (originalCompactTangentEquiv n).symm
    (coordinateTangentMap (compactLeviComplexRestriction n c) Y)

theorem originalLeviCompactTangent_inclusion (c : Fin n → ℝ)
    (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)) :
    (originalCompactLeviAmbientPair n c).inclusion Y =
      (originalLeviCompactTangent n c Y).val := by
  have h := originalCompactTangentEquiv_inclusion n (originalLeviCompactTangent n c Y)
  simpa only [originalLeviCompactTangent, LieEquiv.apply_symm_apply,
    originalCompactLeviAmbientPair, LieHom.comp_apply] using h

/-- The ambient inclusion of the actual compact Levi is faithful. -/
theorem originalCompactLeviAmbient_inclusion_injective (c : Fin n → ℝ) :
    Function.Injective (originalCompactLeviAmbientPair n c).inclusion := by
  intro Y E h
  change (originalSymplecticCartanPair n).inclusion
      (coordinateTangentMap (compactLeviComplexRestriction n c) Y) =
    (originalSymplecticCartanPair n).inclusion
      (coordinateTangentMap (compactLeviComplexRestriction n c) E) at h
  have he := (originalSymplecticCartanPair n).injective_inclusion h
  apply (tangentFunctional_injective (A := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c))
  apply LinearMap.ext
  intro b
  obtain ⟨a, rfl⟩ := compactLeviComplexRestriction_surjective n c b
  have ht := congrArg (fun T ↦ tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) T a) he
  simp only [coordinateTangentMap_functional, LinearMap.comp_apply] at ht
  change tangentFunctional (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) Y
      ((compactLeviComplexRestriction n c) a) =
    tangentFunctional (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) E
      ((compactLeviComplexRestriction n c) a) at ht
  exact ht

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalContentParabolic n μ hμ hc))

/-- The original Levi highest-weight condition gives the native matrix
highest-vector equations on the identical nonzero vector. -/
theorem originalContentCartan_native_matrix_of_highest
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)))
    (ξ : C.Weight) (hξ : C.IsLeviHighestWeight τ ξ) :
    ∃ v, OriginalNativeMatrixHighestVector (signedContent μ) τ.action
      (originalNativeCompactWeightCoordinates n ξ) v := by
  change Module.Dual ℂ (originalNativeCompactCartan n) at ξ
  obtain ⟨v, hv, hcart, hpos⟩ := hξ
  letI := τ.action
  refine ⟨v, hv, ?_, ?_⟩
  · intro Y a hY
    let Z := originalLeviCompactTangent n (signedContent μ) Y
    have hZ : originalNativeCompactLieEquiv n Z = Matrix.diagonal a :=
      (originalLeviNativeTangentMatrix_of_compact n (signedContent μ) Y Z
        (originalLeviCompactTangent_inclusion n (signedContent μ) Y)).symm.trans hY
    let T : originalNativeCompactCartan n := ⟨Z, by
      change (originalNativeCompactLieEquiv n Z).IsDiag
      rw [hZ]
      exact Matrix.isDiag_diagonal a⟩
    have hT : C.tangent T = Y := by
      apply originalCompactLeviAmbient_inclusion_injective n (signedContent μ)
      have ht := C.tangent_eq T
      change (originalCompactLeviAmbientPair n (signedContent μ)).inclusion (C.tangent T) = Z.val at ht
      exact ht.trans (originalLeviCompactTangent_inclusion n (signedContent μ) Y).symm
    have hcoord : originalNativeCompactCartanCoordinates n T = a := by
      change (originalNativeCompactLieEquiv n Z).diag = a
      rw [hZ, Matrix.diag_diagonal]
    have ht := hcart T
    rw [hT] at ht
    have hw : ξ T = ∑ i, originalNativeCompactWeightCoordinates n ξ i * a i := by
      simpa only [hcoord] using originalNativeCompactWeight_eval_coordinates n ξ T
    exact ht.trans (congrArg (fun z : ℂ ↦ z • v) hw)
  · intro Y hY
    let Z := originalLeviCompactTangent n (signedContent μ) Y
    have hZ : Z ∈ positiveRootSubalgebra (originalNativeCompactCartan n)
        (originalNativeCompactWeightData n).positiveElement := by
      apply originalNativeCompact_positive_of_strictUpper n Z
      have hm := originalLeviNativeTangentMatrix_of_compact n (signedContent μ) Y Z
        (originalLeviCompactTangent_inclusion n (signedContent μ) Y)
      simpa only [hm] using hY
    apply hpos Y
    exact ⟨Z, hZ, (originalLeviCompactTangent_inclusion n (signedContent μ) Y).symm⟩

end ClassicalFPP.SectionFour
