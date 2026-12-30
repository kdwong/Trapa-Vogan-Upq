import ClassicalFPP.SectionFourOriginalHighestNativeCriterion

/-! The converse original compact matrix highest-vector criterion. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (n : ℕ)
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "F" => originalNativeCompactLieEquiv n

/-- The original compact highest-weight condition follows from the
ordinary diagonal and strict upper matrix equations on the same vector. -/
theorem originalCompactType_highest_of_matrix_equations
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (α : Fin n → ℂ) (v : Fin δ.dim → ℂ) (hv : v ≠ 0)
    (hdiag : ∀ a : Fin n → ℂ,
      originalCompactMatrixAction n δ.action (Matrix.diagonal a) v = (∑ i, α i * a i) • v)
    (hupper : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j : Fin n, j ≤ i → A i j = 0) → originalCompactMatrixAction n δ.action A v = 0) :
    (D).IsHighestWeight δ (originalNativeCompactWeight n α) := by
  letI := δ.action
  have hact (Y : (P).k) :
      originalCompactMatrixAction n δ.action ((F) Y) v =
        coactComponent (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
          (originalCompactTangentEquiv n Y)) v := by
    simp only [originalCompactMatrixAction, LieHom.comp_apply, LieEquiv.trans_apply,
      LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply]
    rfl
  refine ⟨v, hv, ?_, ?_⟩
  · intro T
    change coactComponent (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
      (originalCompactTangentEquiv n T.val)) v = _
    rw [← hact T.val]
    have he : (F) T.val = Matrix.diagonal (originalNativeCompactCartanCoordinates n T) :=
      T.property.diagonal_diag.symm
    rw [he, hdiag]
    have hw := originalNativeCompactWeight_eval_coordinates n (originalNativeCompactWeight n α) T
    rw [originalNativeCompactWeight_coordinates] at hw
    exact congrArg (fun z : ℂ ↦ z • v) hw.symm
  · intro Y
    change coactComponent (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
      (originalCompactTangentEquiv n Y.val)) v = 0
    rw [← hact Y.val]
    exact hupper _ (originalNativeCompact_positive_matrix_upper n Y.val Y.property)

end ClassicalFPP.SectionFour
