import ClassicalFPP.ProductCoordinateTensor
import Mathlib.Algebra.Lie.Prod

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

section Generic

variable {B₁ B₂ C : Type*} [CommRing B₁] [HopfAlgebra ℂ B₁]
  [CommRing B₂] [HopfAlgebra ℂ B₂] [CommRing C] [HopfAlgebra ℂ C]

private theorem tangentPair_injective (i₁ : B₁ →ₐc[ℂ] C) (i₂ : B₂ →ₐc[ℂ] C)
    (Γ : B₁ ⊗[ℂ] B₂ ≃ₐ[ℂ] C)
    (hΓ : ∀ x y, Γ (x ⊗ₜ[ℂ] y) = i₁ x * i₂ y) :
    Function.Injective ((coordinateTangentMap i₁).prod (coordinateTangentMap i₂)) := by
  intro D E h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change coordinateTangentMap i₁ D = coordinateTangentMap i₁ E at h₁
  change coordinateTangentMap i₂ D = coordinateTangentMap i₂ E at h₂
  have hx (x : B₁) : tangentFunctional C D (i₁ x) = tangentFunctional C E (i₁ x) := by
    have hf := congrArg (tangentFunctional B₁) h₁
    rw [coordinateTangentMap_functional, coordinateTangentMap_functional] at hf
    exact LinearMap.congr_fun hf x
  have hy (y : B₂) : tangentFunctional C D (i₂ y) = tangentFunctional C E (i₂ y) := by
    have hf := congrArg (tangentFunctional B₂) h₂
    rw [coordinateTangentMap_functional, coordinateTangentMap_functional] at hf
    exact LinearMap.congr_fun hf y
  apply tangentFunctional_injective
  apply LinearMap.ext
  intro a
  obtain ⟨t, rfl⟩ := Γ.surjective a
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul x y => rw [hΓ, tangentFunctional_mul, tangentFunctional_mul, hx, hy]

private theorem tangentPair_rightInverse
    (i₁ : B₁ →ₐc[ℂ] C) (i₂ : B₂ →ₐc[ℂ] C)
    (r₁ : C →ₐc[ℂ] B₁) (r₂ : C →ₐc[ℂ] B₂)
    (h₁₁ : r₁.comp i₁ = BialgHom.id ℂ B₁)
    (h₁₂ : r₂.comp i₁ = (Bialgebra.unitBialgHom ℂ B₂).comp (Bialgebra.counitBialgHom ℂ B₁))
    (h₂₁ : r₁.comp i₂ = (Bialgebra.unitBialgHom ℂ B₁).comp (Bialgebra.counitBialgHom ℂ B₂))
    (h₂₂ : r₂.comp i₂ = BialgHom.id ℂ B₂) :
    Function.RightInverse
      (fun p => coordinateTangentMap r₁ p.1 + coordinateTangentMap r₂ p.2)
      ((coordinateTangentMap i₁).prod (coordinateTangentMap i₂)) := by
  have e₁₁ : (coordinateTangentMap i₁).comp (coordinateTangentMap r₁) = LieHom.id := by
    rw [← coordinateTangentMap_comp, h₁₁, coordinateTangentMap_id]
  have e₁₂ : (coordinateTangentMap i₁).comp (coordinateTangentMap r₂) = 0 := by
    rw [← coordinateTangentMap_comp, h₁₂, coordinateTangentMap_unit_counit]
  have e₂₁ : (coordinateTangentMap i₂).comp (coordinateTangentMap r₁) = 0 := by
    rw [← coordinateTangentMap_comp, h₂₁, coordinateTangentMap_unit_counit]
  have e₂₂ : (coordinateTangentMap i₂).comp (coordinateTangentMap r₂) = LieHom.id := by
    rw [← coordinateTangentMap_comp, h₂₂, coordinateTangentMap_id]
  intro p
  apply Prod.ext
  · change coordinateTangentMap i₁ _ = p.1
    rw [map_add]
    change ((coordinateTangentMap i₁).comp (coordinateTangentMap r₁)) p.1 +
      ((coordinateTangentMap i₁).comp (coordinateTangentMap r₂)) p.2 = p.1
    simp only [e₁₁, e₁₂, LieHom.id_apply, LieHom.zero_apply, add_zero]
  · change coordinateTangentMap i₂ _ = p.2
    rw [map_add]
    change ((coordinateTangentMap i₂).comp (coordinateTangentMap r₁)) p.1 +
      ((coordinateTangentMap i₂).comp (coordinateTangentMap r₂)) p.2 = p.2
    simp only [e₂₁, e₂₂, LieHom.id_apply, LieHom.zero_apply, zero_add]

end Generic

variable (A₁ A₂ : Type*) [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem productTangent_rightInverse :
    Function.RightInverse
      (fun p => coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := ℂ ⊗[ℝ] A₁)
          (productCoordinateFst A₁ A₂) p.1 +
        coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := ℂ ⊗[ℝ] A₂)
          (productCoordinateSnd A₁ A₂) p.2)
      ((coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
          (productCoordinateInl A₁ A₂)).prod
        (coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
          (productCoordinateInr A₁ A₂))) := by
  have h := tangentPair_rightInverse (B₁ := ℂ ⊗[ℝ] A₁) (B₂ := ℂ ⊗[ℝ] A₂)
    (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
  have h := h (productCoordinateInl A₁ A₂)
  have h := h (productCoordinateInr A₁ A₂)
  have h := h (productCoordinateFst A₁ A₂)
  have h := h (productCoordinateSnd A₁ A₂)
  have h := h (productCoordinateFst_inl A₁ A₂)
  have h := h (productCoordinateSnd_inl A₁ A₂)
  have h := h (productCoordinateFst_inr A₁ A₂)
  have h := h (productCoordinateSnd_inr A₁ A₂)
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual coordinate product has the product tangent Lie algebra in Corollary 10.2. -/
def productCoordinateTangentEquiv :
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ≃ₗ⁅ℂ⁆
      AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁) × AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂) := by
  have hi := tangentPair_injective (B₁ := ℂ ⊗[ℝ] A₁) (B₂ := ℂ ⊗[ℝ] A₂)
    (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
  have hi := hi (productCoordinateInl A₁ A₂)
  have hi := hi (productCoordinateInr A₁ A₂)
  have hi := hi (productCoordinateTensorEquiv A₁ A₂)
  have hi := hi (productCoordinateTensorEquiv_tmul A₁ A₂)
  have hr := productTangent_rightInverse A₁ A₂
  let f := (coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (productCoordinateInl A₁ A₂)).prod
    (coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (productCoordinateInr A₁ A₂))
  have E := LieEquiv.ofBijective f ⟨hi, hr.surjective⟩
  exact E

theorem productCoordinateTangentEquiv_fst
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) :
    (productCoordinateTangentEquiv A₁ A₂ D).1 =
      coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (productCoordinateInl A₁ A₂) D := rfl

theorem productCoordinateTangentEquiv_snd
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) :
    (productCoordinateTangentEquiv A₁ A₂ D).2 =
      coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (productCoordinateInr A₁ A₂) D := rfl

theorem productCoordinateTangentEquiv_symm_apply
    (D₁ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))
    (D₂ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)) :
    (productCoordinateTangentEquiv A₁ A₂).symm (D₁, D₂) =
      coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := ℂ ⊗[ℝ] A₁)
        (productCoordinateFst A₁ A₂) D₁ +
        coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := ℂ ⊗[ℝ] A₂)
          (productCoordinateSnd A₁ A₂) D₂ := by
  apply (productCoordinateTangentEquiv A₁ A₂).injective
  exact ((productCoordinateTangentEquiv A₁ A₂).apply_symm_apply (D₁, D₂)).trans
    ((productTangent_rightInverse A₁ A₂) (D₁, D₂)).symm

end ClassicalFPP
