import SharedGK.Modules.Basic
import ClassicalFPP.PolynomialCharacterTwist

noncomputable section

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
variable {g l V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup V] [Module ℂ V]

/-- Adding a character before restriction and adding an independent
character after restriction commute, with the former character pulled back. -/
theorem characterTwistAt_interchange (p : g →ₗ⁅ℂ⁆ l)
    (δ : g →ₗ⁅ℂ⁆ ℂ) (χ : l →ₗ⁅ℂ⁆ ℂ) (σ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (x : g) (v : V) :
    characterTwistAt V (characterTwistAt V (σ.comp p) δ 1) (χ.comp p) 1 x v =
      characterTwistAt V ((characterTwistAt V σ χ 1).comp p) δ 1 x v := by
  simp only [characterTwistAt_apply,LieHom.comp_apply,one_mul]
  exact add_right_comm _ _ _

end ClassicalFPP
