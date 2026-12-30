import ClassicalFPP.ClassicalGroup
import Mathlib.Algebra.Category.ModuleCat.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Hom
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open scoped TensorProduct
open Function

namespace ClassicalFPP.RationalComodule

variable {A V W : Type*} [CommRing A] [Bialgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W]

local notation "δ" => TauCeti.Comodule.coact (R := ℂ) (C := A)
local notation "Hom" => TauCeti.Comodule.Hom ℂ A
local notation "SubC" => TauCeti.Subcomodule ℂ A

/-- The linear kernel inherits the coaction because tensoring over the
coefficient field preserves exactness. -/
def kernel (f : Hom V W) : SubC V :=
  TauCeti.Subcomodule.ofSubmodule (LinearMap.ker f.toLinearMap) (by
    intro v hv
    have h : Function.Exact (LinearMap.ker f.toLinearMap).subtype f.toLinearMap := by
      rw [LinearMap.exact_iff, Submodule.range_subtype]
    have ht := Module.Flat.rTensor_exact A h
    change δ v ∈ Set.range (LinearMap.rTensor A (LinearMap.ker f.toLinearMap).subtype)
    apply (ht (δ v)).mp
    have hf : f v = 0 := LinearMap.mem_ker.mp hv
    rw [LinearMap.rTensor_def, f.map_coact_apply, hf, map_zero])

@[simp] theorem kernel_toSubmodule (f : Hom V W) :
    (kernel f).toSubmodule = LinearMap.ker f.toLinearMap := rfl

private theorem le_ker_quotientCoact (S : SubC V) :
    S.carrier ≤ LinearMap.ker ((S.carrier.mkQ.rTensor A).comp δ) := by
  intro v hv
  obtain ⟨t, ht⟩ := S.coact_mem hv
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← ht]
  change TensorProduct.map S.carrier.mkQ LinearMap.id
    (TensorProduct.map S.carrier.subtype LinearMap.id t) = 0
  rw [TensorProduct.map_map]
  have hz : S.carrier.mkQ.comp S.carrier.subtype = 0 := by
    ext x
    exact Submodule.Quotient.mk_eq_zero S.carrier |>.mpr x.property
  simp [hz]

/-- The quotient by a rational submodule carries the descended coaction. -/
@[implicit_reducible] def quotient (S : SubC V) : TauCeti.Comodule ℂ A (V ⧸ S.carrier) := by
  let Q := V ⧸ S.carrier
  let q := S.carrier.mkQ
  let f := q.rTensor A
  let dV : V →ₗ[ℂ] V ⊗[ℂ] A := δ
  let d := S.carrier.liftQ (f.comp δ) (le_ker_quotientCoact S)
  have hd : d.comp q = f.comp δ := S.carrier.liftQ_mkQ _ _
  have hq (x : V) : d (q x) = f (δ x) := LinearMap.congr_fun hd x
  refine ⟨d, ?_, ?_⟩
  · have hleft : (d.rTensor A).comp f = (f.rTensor A).comp (dV.rTensor A) := by
      change (d.rTensor A).comp (q.rTensor A) = _
      rw [← LinearMap.rTensor_comp, hd, LinearMap.rTensor_comp]
    have hassoc :
        (TensorProduct.assoc ℂ Q A A).toLinearMap.comp (f.rTensor A) =
          (q.rTensor (A ⊗[ℂ] A)).comp (TensorProduct.assoc ℂ V A A).toLinearMap := by
      ext x y z
      simp [f]
    have hright : (Coalgebra.comul.lTensor Q).comp f =
        (q.rTensor (A ⊗[ℂ] A)).comp (Coalgebra.comul.lTensor V) := by
      ext x y
      simp [f]
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := S.carrier.mkQ_surjective v
    change TensorProduct.assoc ℂ Q A A ((d.rTensor A) (d (q x))) =
      (Coalgebra.comul.lTensor Q) (d (q x))
    rw [hq, ← LinearMap.comp_apply (d.rTensor A), hleft]
    have h₁ := LinearMap.congr_fun hassoc ((dV.rTensor A) (δ x))
    have h₂ := LinearMap.congr_fun hright (δ x)
    have h₃ := TauCeti.Comodule.coassoc_apply (R := ℂ) (C := A) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁ h₂ ⊢
    rw [h₁, h₃, h₂]
  · have hright : (Coalgebra.counit.lTensor Q).comp f =
        (q.rTensor ℂ).comp (Coalgebra.counit.lTensor V) := by
      ext x y
      simp [f]
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := S.carrier.mkQ_surjective v
    change (Coalgebra.counit.lTensor Q) (d (q x)) = q x ⊗ₜ[ℂ] (1 : ℂ)
    rw [hq, ← LinearMap.comp_apply (Coalgebra.counit.lTensor Q), hright,
      LinearMap.comp_apply, TauCeti.Comodule.lTensor_counit_coact, LinearMap.rTensor_tmul]

/-- The projection to the rational quotient is a comodule map. -/
def quotientMap (S : SubC V) :
    letI := quotient S
    Hom V (V ⧸ S.carrier) :=
  letI := quotient S
  ⟨S.carrier.mkQ, (S.carrier.liftQ_mkQ _ _).symm⟩

end ClassicalFPP.RationalComodule
