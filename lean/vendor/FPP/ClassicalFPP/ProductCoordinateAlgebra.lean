import ClassicalFPP.ProductCoordinateTangent

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable (A₁ A₂ : Type*) [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]

/-- Pullback from the first factor to the product compact group. -/
def productCoordinateInl :
    (ℂ ⊗[ℝ] A₁) →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    ((Bialgebra.TensorProduct.map (BialgHom.id ℝ A₁) (Bialgebra.unitBialgHom ℝ A₂)).comp
      (Bialgebra.TensorProduct.rid ℝ ℝ A₁).symm.toBialgHom)

/-- Pullback from the second factor to the product compact group. -/
def productCoordinateInr :
    (ℂ ⊗[ℝ] A₂) →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    ((Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom ℝ A₁) (BialgHom.id ℝ A₂)).comp
      (Bialgebra.TensorProduct.lid ℝ A₂).symm.toBialgHom)

/-- Restriction to the first compact factor. -/
def productCoordinateFst :
    (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐc[ℂ] (ℂ ⊗[ℝ] A₁) :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    ((Bialgebra.TensorProduct.rid ℝ ℝ A₁).toBialgHom.comp
      (Bialgebra.TensorProduct.map (BialgHom.id ℝ A₁) (Bialgebra.counitBialgHom ℝ A₂)))

/-- Restriction to the second compact factor. -/
def productCoordinateSnd :
    (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐc[ℂ] (ℂ ⊗[ℝ] A₂) :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
    ((Bialgebra.TensorProduct.lid ℝ A₂).toBialgHom.comp
      (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom ℝ A₁) (BialgHom.id ℝ A₂)))

theorem productCoordinateFst_inl :
    (productCoordinateFst A₁ A₂).comp (productCoordinateInl A₁ A₂) =
      BialgHom.id ℂ (ℂ ⊗[ℝ] A₁) := by
  apply BialgHom.coe_linearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro z a
  simp [productCoordinateFst, productCoordinateInl, Bialgebra.unitBialgHom]

theorem productCoordinateSnd_inr :
    (productCoordinateSnd A₁ A₂).comp (productCoordinateInr A₁ A₂) =
      BialgHom.id ℂ (ℂ ⊗[ℝ] A₂) := by
  apply BialgHom.coe_linearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro z a
  simp [productCoordinateSnd, productCoordinateInr, Bialgebra.unitBialgHom]

theorem productCoordinateFst_inr :
    (productCoordinateFst A₁ A₂).comp (productCoordinateInr A₁ A₂) =
      (Bialgebra.unitBialgHom ℂ (ℂ ⊗[ℝ] A₁)).comp
        (Bialgebra.counitBialgHom ℂ (ℂ ⊗[ℝ] A₂)) := by
  apply BialgHom.coe_linearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro z a
  simp [productCoordinateFst, productCoordinateInr, Bialgebra.unitBialgHom,
    TensorProduct.smul_tmul', Complex.real_smul]

theorem productCoordinateSnd_inl :
    (productCoordinateSnd A₁ A₂).comp (productCoordinateInl A₁ A₂) =
      (Bialgebra.unitBialgHom ℂ (ℂ ⊗[ℝ] A₂)).comp
        (Bialgebra.counitBialgHom ℂ (ℂ ⊗[ℝ] A₁)) := by
  apply BialgHom.coe_linearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro z a
  simp [productCoordinateSnd, productCoordinateInl, Bialgebra.unitBialgHom,
    TensorProduct.smul_tmul', Complex.real_smul]

end ClassicalFPP
