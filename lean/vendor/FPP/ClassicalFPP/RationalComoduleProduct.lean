import ClassicalFPP.RationalTangent
import Mathlib.LinearAlgebra.TensorProduct.Prod

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {A V W T : Type*} [CommRing A] [Bialgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T]

private abbrev p₁ := LinearMap.fst ℂ V W
private abbrev p₂ := LinearMap.snd ℂ V W

private theorem fst_rTensor (x : (V × W) ⊗[ℂ] T) :
    (p₁.rTensor T) x = (TensorProduct.prodLeft ℂ ℂ V W T x).1 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x t => cases x; rfl
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]

private theorem snd_rTensor (x : (V × W) ⊗[ℂ] T) :
    (p₂.rTensor T) x = (TensorProduct.prodLeft ℂ ℂ V W T x).2 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x t => cases x; rfl
  | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy]

private theorem tensor_prod_ext {x y : (V × W) ⊗[ℂ] T}
    (h₁ : p₁.rTensor T x = p₁.rTensor T y) (h₂ : p₂.rTensor T x = p₂.rTensor T y) : x = y := by
  apply (TensorProduct.prodLeft ℂ ℂ V W T).injective
  exact Prod.ext (by simpa only [fst_rTensor] using h₁) (by simpa only [snd_rTensor] using h₂)

private theorem assoc_rTensor (p : V →ₗ[ℂ] W) (z : (V ⊗[ℂ] A) ⊗[ℂ] A) :
    p.rTensor (A ⊗[ℂ] A) (TensorProduct.assoc ℂ V A A z) =
      TensorProduct.assoc ℂ W A A ((p.rTensor A).rTensor A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul v b => simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul]

private theorem rTensor_lTensor (p : V →ₗ[ℂ] W) (f : A →ₗ[ℂ] T) (z : V ⊗[ℂ] A) :
    p.rTensor T (f.lTensor V z) = f.lTensor W (p.rTensor A z) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]

variable (d₁ : TauCeti.Comodule ℂ A V) (d₂ : TauCeti.Comodule ℂ A W)

private def δ : V × W →ₗ[ℂ] (V × W) ⊗[ℂ] A :=
  (TensorProduct.prodLeft ℂ ℂ V W A).symm.toLinearMap.comp
    ((d₁.coact.comp p₁).prod (d₂.coact.comp p₂))

private theorem fst_δ : (p₁.rTensor A).comp (δ d₁ d₂) = d₁.coact.comp p₁ := by
  apply LinearMap.ext
  intro v
  simp [δ, fst_rTensor]

private theorem snd_δ : (p₂.rTensor A).comp (δ d₁ d₂) = d₂.coact.comp p₂ := by
  apply LinearMap.ext
  intro v
  simp [δ, snd_rTensor]

private theorem coassoc_projection {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (D : M →ₗ[ℂ] M ⊗[ℂ] A)
    (d : TauCeti.Comodule ℂ A N) (p : M →ₗ[ℂ] N)
    (h : (p.rTensor A).comp D = d.coact.comp p) (w : M) :
    p.rTensor (A ⊗[ℂ] A)
      (TensorProduct.assoc ℂ M A A (D.rTensor A (D w))) =
    p.rTensor (A ⊗[ℂ] A) ((Coalgebra.comul (R := ℂ)).lTensor M (D w)) := by
  have hp : (p.rTensor A) (D w) = d.coact (p w) := LinearMap.congr_fun h w
  rw [assoc_rTensor, ← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_comp_apply,
    rTensor_lTensor, hp]
  let _ := d
  exact TauCeti.Comodule.coassoc_apply (R := ℂ) (C := A) (p w)

private theorem counit_projection {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (D : M →ₗ[ℂ] M ⊗[ℂ] A)
    (d : TauCeti.Comodule ℂ A N) (p : M →ₗ[ℂ] N)
    (h : (p.rTensor A).comp D = d.coact.comp p) (w : M) :
    p.rTensor ℂ ((Coalgebra.counit (R := ℂ)).lTensor M (D w)) =
      p.rTensor ℂ (w ⊗ₜ[ℂ] (1 : ℂ)) := by
  have hp : (p.rTensor A) (D w) = d.coact (p w) := LinearMap.congr_fun h w
  rw [rTensor_lTensor, hp, LinearMap.rTensor_tmul]
  let _ := d
  exact TauCeti.Comodule.lTensor_counit_coact (R := ℂ) (C := A) (p w)

set_option maxHeartbeats 450000 in
/-- The rational coaction on a direct product of two vector spaces with coactions. -/
@[instance_reducible] def product : TauCeti.Comodule ℂ A (V × W) where
  coact := δ d₁ d₂
  coassoc := by
    apply LinearMap.ext
    intro v
    change TensorProduct.assoc ℂ (V × W) A A ((δ d₁ d₂).rTensor A (δ d₁ d₂ v)) =
      (Coalgebra.comul (R := ℂ)).lTensor (V × W) (δ d₁ d₂ v)
    exact tensor_prod_ext (V := V) (W := W) (T := A ⊗[ℂ] A)
      (coassoc_projection (δ d₁ d₂) d₁ (LinearMap.fst ℂ V W) (fst_δ d₁ d₂) v)
      (coassoc_projection (δ d₁ d₂) d₂ (LinearMap.snd ℂ V W) (snd_δ d₁ d₂) v)
  lTensor_counit_comp_coact := by
    apply LinearMap.ext
    intro v
    change (Coalgebra.counit (R := ℂ)).lTensor (V × W) (δ d₁ d₂ v) = v ⊗ₜ[ℂ] (1 : ℂ)
    exact tensor_prod_ext (V := V) (W := W) (T := ℂ)
      (counit_projection (δ d₁ d₂) d₁ (LinearMap.fst ℂ V W) (fst_δ d₁ d₂) v)
      (counit_projection (δ d₁ d₂) d₂ (LinearMap.snd ℂ V W) (snd_δ d₁ d₂) v)

abbrev productFst : letI := d₁; letI := product d₁ d₂; Hom ℂ A (V × W) V :=
  letI := d₁
  letI := product d₁ d₂
  ⟨p₁, fst_δ d₁ d₂⟩

abbrev productSnd : letI := d₂; letI := product d₁ d₂; Hom ℂ A (V × W) W :=
  letI := d₂
  letI := product d₁ d₂
  ⟨p₂, snd_δ d₁ d₂⟩

variable [TauCeti.Comodule ℂ A T]

/-- The two components of a map into a product determine its rational coaction identity. -/
def productLift :
    letI := d₁
    letI := d₂
    letI := product d₁ d₂
    Hom ℂ A T V → Hom ℂ A T W → Hom ℂ A T (V × W) := by
  letI := d₁
  letI := d₂
  letI := product d₁ d₂
  intro f h
  let k := f.toLinearMap.prod h.toLinearMap
  refine ⟨k, ?_⟩
  apply LinearMap.ext
  intro v
  apply tensor_prod_ext (V := V) (W := W)
  · have e : p₁.comp k = f.toLinearMap := rfl
    change p₁.rTensor A (k.rTensor A (coact (C := A) v)) =
      p₁.rTensor A ((product d₁ d₂).coact (k v))
    rw [← LinearMap.rTensor_comp_apply, e]
    exact (f.map_coact_apply v).trans ((productFst d₁ d₂).map_coact_apply (k v)).symm
  · have e : p₂.comp k = h.toLinearMap := rfl
    change p₂.rTensor A (k.rTensor A (coact (C := A) v)) =
      p₂.rTensor A ((product d₁ d₂).coact (k v))
    rw [← LinearMap.rTensor_comp_apply, e]
    exact (h.map_coact_apply v).trans ((productSnd d₁ d₂).map_coact_apply (k v)).symm

/-- Transfer a rational coaction along a linear equivalence. -/
@[instance_reducible] def transport (c : TauCeti.Comodule ℂ A V) (e : W ≃ₗ[ℂ] V) :
    TauCeti.Comodule ℂ A W := by
  let D := (e.rTensor A).symm.toLinearMap.comp (c.coact.comp e.toLinearMap)
  have h : (e.toLinearMap.rTensor A).comp D = c.coact.comp e.toLinearMap := by
    ext v
    exact (e.rTensor A).apply_symm_apply _
  refine ⟨D, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    apply (e.rTensor (A ⊗[ℂ] A)).injective
    exact coassoc_projection D c e.toLinearMap h v
  · apply LinearMap.ext
    intro v
    apply (e.rTensor ℂ).injective
    exact counit_projection D c e.toLinearMap h v

/-- The equivalence used to transfer a coaction is colinear. -/
def transportHom (c : TauCeti.Comodule ℂ A V) (e : W ≃ₗ[ℂ] V) :
    letI := c
    letI := transport c e
    Hom ℂ A W V := by
  let := c
  let := transport c e
  refine ⟨e.toLinearMap, LinearMap.ext fun v ↦ ?_⟩
  exact (e.rTensor A).apply_symm_apply _

end ClassicalFPP.RationalComodule

