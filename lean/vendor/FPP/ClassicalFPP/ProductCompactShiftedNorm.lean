import ClassicalFPP.ProductCompactWeightForm

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

private theorem shift_map {U V Z : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (W : (U × V) ≃ₗ[ℂ] Z) (μ ρ : U × V) :
    W μ + (2 : ℕ) • W ρ = W (μ.1 + (2 : ℕ) • ρ.1, μ.2 + (2 : ℕ) • ρ.2) := by
  rw [← map_nsmul, ← map_add]
  apply congrArg W
  apply Prod.ext <;> simp

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open scoped Classical in
/-- The squared shifted norm on the original product compact Cartan is the
weighted sum of the factor Vogan costs, with the actual positive-root half-sum. -/
theorem productCompactShiftedNorm (a b : ℝ)
    (μ : Module.Dual ℂ D₁.h × Module.Dual ℂ D₂.h) :
    let ρ : Module.Dual ℂ (productCompactCartan P Q D₁.h D₂.h) :=
      (1 / 2 : ℂ) • ∑ γ ∈ Finset.univ.filter
        (fun γ : (productCompactCartan P Q D₁.h D₂.h).root =>
          0 < (γ.val (productCompactPositiveElement D₁ D₂)).re), γ.val.toLinear
    productCompactWeightForm D₁ D₂ a b
      (productCompactWeightEquiv P Q D₁.h D₂.h μ + 2 • ρ)
      (productCompactWeightEquiv P Q D₁.h D₂.h μ + 2 • ρ) =
        a * D₁.cost μ.1 + b * D₂.cost μ.2 := by
  classical
  let W := productCompactWeightEquiv P Q D₁.h D₂.h
  have hρ := productCompactRho P Q D₁.h D₂.h D₁.positiveElement D₂.positiveElement
  change (1 / 2 : ℂ) • ∑ γ ∈ Finset.univ.filter
    (fun γ : (productCompactCartan P Q D₁.h D₂.h).root =>
      0 < (γ.val (productCompactPositiveElement D₁ D₂)).re), γ.val.toLinear =
        W (D₁.rho, D₂.rho) at hρ
  dsimp only
  rw [hρ]
  have hs := shift_map W μ (D₁.rho, D₂.rho)
  rw [hs, productCompactWeightForm_apply D₁ D₂ a b]
  rfl

end ClassicalFPP
