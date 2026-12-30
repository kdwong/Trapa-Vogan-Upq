import ClassicalFPP.ProductCoordinateTensor

/-! Complexification of product coordinates as a bialgebra equivalence. -/

noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable (A₁ A₂ : Type*) [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]

private def productCoordinateTensorHom :
    (ℂ ⊗[ℝ] A₁) ⊗[ℂ] (ℂ ⊗[ℝ] A₂) →ₐc[ℂ] ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂) :=
  (Bialgebra.mulBialgHom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))).comp
    (Bialgebra.TensorProduct.map (R := ℂ) (S := ℂ)
      (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂))

private theorem productCoordinateTensorHom_toAlgHom :
    (productCoordinateTensorHom A₁ A₂).toAlgHom =
      (productCoordinateTensorEquiv A₁ A₂).toAlgHom := by
  apply AlgHom.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change productCoordinateInl A₁ A₂ x * productCoordinateInr A₁ A₂ y =
      productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] y)
    exact (productCoordinateTensorEquiv_tmul A₁ A₂ x y).symm

/-- The established algebra equivalence between complexified product
coordinates also preserves the counit and comultiplication. -/
def productCoordinateTensorBialgEquiv :
    (ℂ ⊗[ℝ] A₁) ⊗[ℂ] (ℂ ⊗[ℝ] A₂) ≃ₐc[ℂ] ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂) := by
  have he : (productCoordinateTensorEquiv A₁ A₂).toLinearMap =
      (productCoordinateTensorHom A₁ A₂).toLinearMap :=
    congrArg AlgHom.toLinearMap (productCoordinateTensorHom_toAlgHom A₁ A₂).symm
  refine { (productCoordinateTensorEquiv A₁ A₂).toLinearEquiv,
      (productCoordinateTensorEquiv A₁ A₂).toMulEquiv with
    counit_comp := ?_
    map_comp_comul := ?_ }
  · change Coalgebra.counit ∘ₗ (productCoordinateTensorEquiv A₁ A₂).toLinearMap = _
    rw [he]
    exact (productCoordinateTensorHom A₁ A₂).counit_comp
  · change TensorProduct.map (productCoordinateTensorEquiv A₁ A₂).toLinearMap
      (productCoordinateTensorEquiv A₁ A₂).toLinearMap ∘ₗ Coalgebra.comul =
        Coalgebra.comul ∘ₗ (productCoordinateTensorEquiv A₁ A₂).toLinearMap
    rw [he]
    exact (productCoordinateTensorHom A₁ A₂).map_comp_comul

theorem productCoordinateTensorBialgEquiv_apply
    (t : (ℂ ⊗[ℝ] A₁) ⊗[ℂ] (ℂ ⊗[ℝ] A₂)) :
    productCoordinateTensorBialgEquiv A₁ A₂ t = productCoordinateTensorEquiv A₁ A₂ t := rfl

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

/-- Two coordinate maps to a common commutative Hopf algebra determine
the rational restriction from the original compact product. -/
def productCoordinateLift
    (f : (ℂ ⊗[ℝ] A₁) →ₐc[ℂ] B) (g : (ℂ ⊗[ℝ] A₂) →ₐc[ℂ] B) :
    (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐc[ℂ] B :=
  ((Bialgebra.mulBialgHom ℂ B).comp (Bialgebra.TensorProduct.map f g)).comp
    (productCoordinateTensorBialgEquiv A₁ A₂).symm.toBialgHom

theorem productCoordinateLift_tmul
    (f : (ℂ ⊗[ℝ] A₁) →ₐc[ℂ] B) (g : (ℂ ⊗[ℝ] A₂) →ₐc[ℂ] B)
    (x : ℂ ⊗[ℝ] A₁) (y : ℂ ⊗[ℝ] A₂) :
    productCoordinateLift A₁ A₂ f g (productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] y)) =
      f x * g y := by
  rw [← productCoordinateTensorBialgEquiv_apply]
  change (Bialgebra.mulBialgHom ℂ B)
    (Bialgebra.TensorProduct.map f g
      ((productCoordinateTensorBialgEquiv A₁ A₂).symm
        (productCoordinateTensorBialgEquiv A₁ A₂ (x ⊗ₜ[ℂ] y)))) = _
  rw [BialgEquiv.symm_apply_apply]
  rfl

theorem productCoordinateLift_inl
    (f : (ℂ ⊗[ℝ] A₁) →ₐc[ℂ] B) (g : (ℂ ⊗[ℝ] A₂) →ₐc[ℂ] B) :
    (productCoordinateLift A₁ A₂ f g).comp (productCoordinateInl A₁ A₂) = f := by
  apply DFunLike.ext
  intro x
  change productCoordinateLift A₁ A₂ f g (productCoordinateInl A₁ A₂ x) = f x
  rw [← productCoordinateTensorEquiv_inl, productCoordinateLift_tmul, map_one, mul_one]

theorem productCoordinateLift_inr
    (f : (ℂ ⊗[ℝ] A₁) →ₐc[ℂ] B) (g : (ℂ ⊗[ℝ] A₂) →ₐc[ℂ] B) :
    (productCoordinateLift A₁ A₂ f g).comp (productCoordinateInr A₁ A₂) = g := by
  apply DFunLike.ext
  intro x
  change productCoordinateLift A₁ A₂ f g (productCoordinateInr A₁ A₂ x) = g x
  rw [← productCoordinateTensorEquiv_inr, productCoordinateLift_tmul, map_one, one_mul]

theorem productCoordinateLift_self :
    productCoordinateLift A₁ A₂ (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂) =
      BialgHom.id ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) := by
  apply DFunLike.ext
  intro z
  obtain ⟨w, rfl⟩ := (productCoordinateTensorEquiv A₁ A₂).surjective z
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [productCoordinateLift_tmul]
    exact (productCoordinateTensorEquiv_tmul A₁ A₂ x y).symm

section ChangeFirstFactor

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]

/-- A change of complex coordinates on the first compact factor,
extended by the identity on the second factor. -/
def productCoordinateCongrLeft (e : (ℂ ⊗[ℝ] A₁) ≃ₐc[ℂ] (ℂ ⊗[ℝ] A₀)) :
    (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₀ ⊗[ℝ] A₂)) := by
  let t := Bialgebra.TensorProduct.map e.toBialgHom (BialgHom.id ℂ (ℂ ⊗[ℝ] A₂))
  have ht : Function.Bijective t := by
    change Function.Bijective
      (Algebra.TensorProduct.congr e.toAlgEquiv (AlgEquiv.refl : (ℂ ⊗[ℝ] A₂) ≃ₐ[ℂ] _))
    exact (Algebra.TensorProduct.congr e.toAlgEquiv (AlgEquiv.refl : (ℂ ⊗[ℝ] A₂) ≃ₐ[ℂ] _)).bijective
  exact (productCoordinateTensorBialgEquiv A₁ A₂).symm.trans
    ((BialgEquiv.ofBijective t ht).trans (productCoordinateTensorBialgEquiv A₀ A₂))

theorem productCoordinateCongrLeft_inl (e : (ℂ ⊗[ℝ] A₁) ≃ₐc[ℂ] (ℂ ⊗[ℝ] A₀)) :
    (productCoordinateCongrLeft A₁ A₂ e).toBialgHom.comp (productCoordinateInl A₁ A₂) =
      (productCoordinateInl A₀ A₂).comp e.toBialgHom := by
  apply DFunLike.ext
  intro x
  change productCoordinateCongrLeft A₁ A₂ e (productCoordinateInl A₁ A₂ x) = _
  have hx := productCoordinateTensorEquiv_inl A₁ A₂ x
  change (productCoordinateTensorBialgEquiv A₁ A₂) (x ⊗ₜ[ℂ] 1) =
    productCoordinateInl A₁ A₂ x at hx
  rw [← hx]
  change (productCoordinateTensorBialgEquiv A₀ A₂)
      ((Bialgebra.TensorProduct.map e.toBialgHom (BialgHom.id ℂ (ℂ ⊗[ℝ] A₂)))
        ((productCoordinateTensorBialgEquiv A₁ A₂).symm
          (productCoordinateTensorBialgEquiv A₁ A₂ (x ⊗ₜ[ℂ] 1)))) =
    productCoordinateInl A₀ A₂ (e x)
  rw [BialgEquiv.symm_apply_apply, Bialgebra.TensorProduct.map_tmul]
  exact productCoordinateTensorEquiv_inl A₀ A₂ (e x)

theorem productCoordinateCongrLeft_inr (e : (ℂ ⊗[ℝ] A₁) ≃ₐc[ℂ] (ℂ ⊗[ℝ] A₀)) :
    (productCoordinateCongrLeft A₁ A₂ e).toBialgHom.comp (productCoordinateInr A₁ A₂) =
      productCoordinateInr A₀ A₂ := by
  apply DFunLike.ext
  intro x
  change productCoordinateCongrLeft A₁ A₂ e (productCoordinateInr A₁ A₂ x) = _
  have hx := productCoordinateTensorEquiv_inr A₁ A₂ x
  change (productCoordinateTensorBialgEquiv A₁ A₂) (1 ⊗ₜ[ℂ] x) =
    productCoordinateInr A₁ A₂ x at hx
  rw [← hx]
  change (productCoordinateTensorBialgEquiv A₀ A₂)
      ((Bialgebra.TensorProduct.map e.toBialgHom (BialgHom.id ℂ (ℂ ⊗[ℝ] A₂)))
        ((productCoordinateTensorBialgEquiv A₁ A₂).symm
          (productCoordinateTensorBialgEquiv A₁ A₂ (1 ⊗ₜ[ℂ] x)))) =
    productCoordinateInr A₀ A₂ x
  rw [BialgEquiv.symm_apply_apply, Bialgebra.TensorProduct.map_tmul, map_one]
  exact productCoordinateTensorEquiv_inr A₀ A₂ x

end ChangeFirstFactor

end ClassicalFPP
