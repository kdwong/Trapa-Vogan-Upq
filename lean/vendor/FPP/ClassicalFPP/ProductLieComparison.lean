import SharedGK.Modules.Basic
import ClassicalFPP.ClassicalGroup
import Mathlib.LinearAlgebra.TensorProduct.Prod

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP

variable (g h : Type*) [LieRing g] [LieAlgebra ℝ g] [LieRing h] [LieAlgebra ℝ h]

/-- Complexification of the original product Lie algebra in Corollary 10.2. -/
def productComplexificationLieEquiv :
    (ℂ ⊗[ℝ] (g × h)) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h) where
  __ := TensorProduct.prodRight ℝ ℂ ℂ g h
  map_lie' {x y} := by
    let f := (Langlands.RealCoveringGroups.complexificationLieHom (LieHom.fst ℝ g h)).prod
      (Langlands.RealCoveringGroups.complexificationLieHom (LieHom.snd ℝ g h))
    have he : (TensorProduct.prodRight ℝ ℂ ℂ g h).toLinearMap = f.toLinearMap :=
      TensorProduct.AlgebraTensorModule.ext (fun _ _ => rfl)
    change (TensorProduct.prodRight ℝ ℂ ℂ g h).toLinearMap ⁅x, y⁆ =
      ⁅(TensorProduct.prodRight ℝ ℂ ℂ g h).toLinearMap x,
        (TensorProduct.prodRight ℝ ℂ ℂ g h).toLinearMap y⁆
    rw [he]
    exact f.map_lie x y

theorem productComplexificationLieEquiv_tmul (z : ℂ) (x : g) (y : h) :
    productComplexificationLieEquiv g h (z ⊗ₜ[ℝ] (x, y)) =
      (z ⊗ₜ[ℝ] x, z ⊗ₜ[ℝ] y) := rfl

/-- The ambient Killing form has no mixed terms between product factors. -/
theorem killingForm_product_apply {𝕜 g h : Type*} [Field 𝕜]
    [LieRing g] [LieAlgebra 𝕜 g] [LieRing h] [LieAlgebra 𝕜 h]
    [FiniteDimensional 𝕜 g] [FiniteDimensional 𝕜 h] (x y : g × h) :
    killingForm 𝕜 (g × h) x y =
      killingForm 𝕜 g x.1 y.1 + killingForm 𝕜 h x.2 y.2 := by
  simp only [killingForm_apply_apply]
  change LinearMap.trace 𝕜 (g × h)
    ((ad 𝕜 g x.1 ∘ₗ ad 𝕜 g y.1).prodMap (ad 𝕜 h x.2 ∘ₗ ad 𝕜 h y.2)) = _
  rw [LinearMap.trace_prodMap']

end ClassicalFPP
