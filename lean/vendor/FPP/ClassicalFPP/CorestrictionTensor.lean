import ClassicalFPP.CompactTypeInflation

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

section Tensor

variable {C D M N : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing D] [HopfAlgebra ℂ D]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

private theorem tensorCombine_corestrict (φ : C →ₐc[ℂ] D)
    (x : M ⊗[ℂ] C) (y : N ⊗[ℂ] C) :
    TensorProduct.map (LinearMap.id : Module.End ℂ (M ⊗[ℂ] N)) φ.toCoalgHom.toLinearMap
        (tensorCombine (x ⊗ₜ[ℂ] y)) =
      tensorCombine ((TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap x) ⊗ₜ[ℂ]
        (TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap y)) := by
  have hlin : φ.toAlgHom.toLinearMap = φ.toCoalgHom.toLinearMap := by
    ext a
    rfl
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_def, hlin] using
    LinearMap.congr_fun (lTensor_comp_tensorCombine (M := M) (N := N) φ.toAlgHom) (x ⊗ₜ[ℂ] y)

/-- Components of an inflated coaction are obtained by composing the
linear functional with the coordinate map. -/
theorem corestrict_coactComponent (φ : C →ₗc[ℂ] D)
    (c : TauCeti.Comodule ℂ C M) (ℓ : D →ₗ[ℂ] ℂ) (m : M) :
    (letI := corestrictRationalComodule φ c; coactComponent ℓ m) =
      (letI := c; coactComponent (ℓ.comp φ.toLinearMap) m) := by
  let _ := c
  change LinearMap.tensorComponent ℓ
    (TensorProduct.map LinearMap.id φ.toLinearMap (c.coact m)) =
      LinearMap.tensorComponent (ℓ.comp φ.toLinearMap) (c.coact m)
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]

/-- Inflation along a coordinate bialgebra map commutes with the
actual rational tensor-product coaction. -/
theorem corestrict_tensor_eq (φ : C →ₐc[ℂ] D)
    (c : TauCeti.Comodule ℂ C M) (d : TauCeti.Comodule ℂ C N) :
    corestrictRationalComodule φ.toCoalgHom (letI := c; letI := d; tensor ℂ C M N) =
      (letI := corestrictRationalComodule φ.toCoalgHom c
       letI := corestrictRationalComodule φ.toCoalgHom d
       tensor ℂ D M N) := by
  let _ := c
  let _ := d
  let _ := corestrictRationalComodule φ.toCoalgHom c
  let _ := corestrictRationalComodule φ.toCoalgHom d
  apply TauCeti.Comodule.ext
  apply TensorProduct.ext'
  intro m n
  change TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap
      (tensorCoact (R := ℂ) (C := C) (m ⊗ₜ[ℂ] n)) =
    tensorCoact (R := ℂ) (C := D) (m ⊗ₜ[ℂ] n)
  rw [tensorCoact_tmul, tensorCoact_tmul]
  exact tensorCombine_corestrict φ (c.coact m) (d.coact n)

end Tensor

section TensorHom

variable {C D M N L : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing D] [HopfAlgebra ℂ D]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup L] [Module ℂ L]

/-- Inflation of a rational bilinear map, on the actual tensor coactions. -/
def corestrictTensorHom (φ : C →ₐc[ℂ] D)
    (c : TauCeti.Comodule ℂ C M) (d : TauCeti.Comodule ℂ C N)
    (e : TauCeti.Comodule ℂ C L)
    (F : letI := c; letI := d; letI := e; letI := tensor ℂ C M N
      Hom ℂ C (M ⊗[ℂ] N) L) :
    letI := corestrictRationalComodule φ.toCoalgHom c
    letI := corestrictRationalComodule φ.toCoalgHom d
    letI := corestrictRationalComodule φ.toCoalgHom e
    letI := tensor ℂ D M N
    Hom ℂ D (M ⊗[ℂ] N) L := by
  let _ := c
  let _ := d
  let _ := e
  let t := tensor ℂ C M N
  let _ := t
  let _ := corestrictRationalComodule φ.toCoalgHom t
  let _ := corestrictRationalComodule φ.toCoalgHom e
  let g := corestrictHom φ.toCoalgHom F
  have hg := g.map_coact
  have ht := corestrict_tensor_eq φ c d
  change TensorProduct.map F.toLinearMap LinearMap.id ∘ₗ
      (corestrictRationalComodule φ.toCoalgHom t).coact =
    (corestrictRationalComodule φ.toCoalgHom e).coact ∘ₗ F.toLinearMap at hg
  rw [ht] at hg
  let _ := corestrictRationalComodule φ.toCoalgHom c
  let _ := corestrictRationalComodule φ.toCoalgHom d
  let _ := tensor ℂ D M N
  exact ⟨F.toLinearMap, hg⟩

end TensorHom

variable {A₁ A₂ U V : Type*} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Inflation preserves and reflects rational tensor constituents. -/
theorem compactType_occurs_tensor_corestrict_iff
    (φ : (ℂ ⊗[ℝ] A₁) →ₐc[ℂ] (ℂ ⊗[ℝ] A₂)) (hφ : Function.Injective φ)
    (σ : CompactType A₁) (c : RationalRepresentation A₁ U) (d : RationalRepresentation A₁ V) :
    (corestrictCompactType φ.toCoalgHom hφ σ).Occurs
        (letI := corestrictRationalComodule φ.toCoalgHom c
         letI := corestrictRationalComodule φ.toCoalgHom d
         tensor ℂ (ℂ ⊗[ℝ] A₂) U V) ↔
      σ.Occurs (letI := c; letI := d; tensor ℂ (ℂ ⊗[ℝ] A₁) U V) := by
  have he := corestrict_tensor_eq φ c d
  have ho := compactType_occurs_corestrict_iff φ.toCoalgHom hφ σ
    (letI := c; letI := d; tensor ℂ (ℂ ⊗[ℝ] A₁) U V)
  simpa only [he] using ho

end ClassicalFPP
