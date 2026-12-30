import ClassicalFPP.SectionSixMatrixWeights

/-! Generalized weights of a diagonal matrix action are weights. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

section Weights

variable {H M J : Type*} [LieRing H] [LieAlgebra ℂ H] [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module ℂ M] [LieRingModule H M] [LieModule ℂ H M]
  [Fintype J] [DecidableEq J]

theorem matrix_genWeight_lie_eq_smul (F : M →ₗ[ℂ] Matrix J J ℂ)
    (hFinj : Function.Injective F) (w : J → H →ₗ[ℂ] ℂ)
    (hF : ∀ T x i j, F ⁅T, x⁆ i j = (w i T - w j T) * F x i j)
    (χ : H → ℂ) (x : M) (hx : x ∈ genWeightSpace M χ) (T : H) :
    ⁅T, x⁆ = χ T • x := by
  apply hFinj
  ext i j
  rw [hF, map_smul]
  change (w i T - w j T) * F x i j = χ T * F x i j
  by_cases hij : F x i j = 0
  · rw [hij, mul_zero, mul_zero]
  · rw [matrix_genWeight_entry F w hF χ x hx i j hij T]

end Weights

end ClassicalFPP.SectionSix
