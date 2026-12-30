import ClassicalFPP.ProductCoordinateAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable (A₁ A₂ : Type*) [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]

/-- Complexification commutes with the product coordinate algebra in Corollary 10.2. -/
def productCoordinateTensorEquiv :
    (ℂ ⊗[ℝ] A₁) ⊗[ℂ] (ℂ ⊗[ℝ] A₂) ≃ₐ[ℂ] ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂) :=
  (Algebra.TensorProduct.cancelBaseChange ℝ ℂ ℂ (ℂ ⊗[ℝ] A₁) A₂).trans
    (Algebra.TensorProduct.assoc ℝ ℝ ℂ ℂ A₁ A₂)

theorem productCoordinateTensorEquiv_inl (x : ℂ ⊗[ℝ] A₁) :
    productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] 1) = productCoordinateInl A₁ A₂ x := by
  have h : (productCoordinateTensorEquiv A₁ A₂).toAlgHom.comp
      (Algebra.TensorProduct.includeLeft : (ℂ ⊗[ℝ] A₁) →ₐ[ℂ]
        (ℂ ⊗[ℝ] A₁) ⊗[ℂ] (ℂ ⊗[ℝ] A₂)) = (productCoordinateInl A₁ A₂).toAlgHom := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    simp [productCoordinateTensorEquiv, productCoordinateInl,
      Bialgebra.unitBialgHom, Algebra.TensorProduct.one_def]
  exact AlgHom.congr_fun h x

theorem productCoordinateTensorEquiv_inr (y : ℂ ⊗[ℝ] A₂) :
    productCoordinateTensorEquiv A₁ A₂ (1 ⊗ₜ[ℂ] y) = productCoordinateInr A₁ A₂ y := by
  have h : (productCoordinateTensorEquiv A₁ A₂).toAlgHom.comp
      (Algebra.TensorProduct.includeRight : (ℂ ⊗[ℝ] A₂) →ₐ[ℂ]
        (ℂ ⊗[ℝ] A₁) ⊗[ℂ] (ℂ ⊗[ℝ] A₂)) = (productCoordinateInr A₁ A₂).toAlgHom := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    simp [productCoordinateTensorEquiv, productCoordinateInr,
      Bialgebra.unitBialgHom, Algebra.TensorProduct.one_def]
  exact AlgHom.congr_fun h y

theorem productCoordinateTensorEquiv_tmul (x : ℂ ⊗[ℝ] A₁) (y : ℂ ⊗[ℝ] A₂) :
    productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] y) =
      productCoordinateInl A₁ A₂ x * productCoordinateInr A₁ A₂ y := by
  rw [← productCoordinateTensorEquiv_inl A₁ A₂ x,
    ← productCoordinateTensorEquiv_inr A₁ A₂ y, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end ClassicalFPP
