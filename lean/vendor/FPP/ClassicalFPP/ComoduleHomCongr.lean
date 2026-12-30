import SharedGK.Modules.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Hom
import Mathlib.LinearAlgebra.TensorProduct.Map

noncomputable section

open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {R B : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B] [Coalgebra R B]

/-- The inverse of a colinear linear equivalence. -/
def comoduleInverse {U V : Type*}
    [AddCommMonoid U] [Module R U] [TauCeti.Comodule R B U]
    [AddCommMonoid V] [Module R V] [TauCeti.Comodule R B V]
    (e : U ≃ₗ[R] V)
    (he : e.toLinearMap.rTensor B ∘ₗ coact = coact ∘ₗ e.toLinearMap) :
    Hom R B V U :=
  ⟨e.symm.toLinearMap, LinearMap.ext fun v ↦ by
    have h := LinearMap.congr_fun he (e.symm v)
    change TensorProduct.map e.toLinearMap LinearMap.id (coact (C := B) (e.symm v)) =
      coact (C := B) (e (e.symm v)) at h
    rw [e.apply_symm_apply] at h
    have he' := congrArg (TensorProduct.map e.symm.toLinearMap (LinearMap.id : B →ₗ[R] B)) h
    simpa [TensorProduct.map_map] using he'.symm⟩

/-- Colinear linear equivalences of the two coefficient spaces identify
their spaces of colinear maps. -/
def linearEquivComoduleHomCongr {U U' V V' : Type*}
    [AddCommMonoid U] [Module R U] [TauCeti.Comodule R B U]
    [AddCommMonoid U'] [Module R U'] [TauCeti.Comodule R B U']
    [AddCommMonoid V] [Module R V] [TauCeti.Comodule R B V]
    [AddCommMonoid V'] [Module R V'] [TauCeti.Comodule R B V']
    (e : U ≃ₗ[R] U') (d : V ≃ₗ[R] V')
    (he : e.toLinearMap.rTensor B ∘ₗ coact = coact ∘ₗ e.toLinearMap)
    (hd : d.toLinearMap.rTensor B ∘ₗ coact = coact ∘ₗ d.toLinearMap) :
    Hom R B U V ≃ₗ[R] Hom R B U' V' := by
  let e₁ : Hom R B U U' := ⟨e.toLinearMap, he⟩
  let d₁ : Hom R B V V' := ⟨d.toLinearMap, hd⟩
  let e₂ := comoduleInverse e he
  let d₂ := comoduleInverse d hd
  exact
    { toFun := fun f ↦ d₁.comp (f.comp e₂)
      invFun := fun f ↦ d₂.comp (f.comp e₁)
      left_inv := fun f ↦ Hom.ext fun x ↦ by
        change d.symm (d (f (e.symm (e x)))) = f x
        rw [e.symm_apply_apply, d.symm_apply_apply]
      right_inv := fun f ↦ Hom.ext fun x ↦ by
        change d (d.symm (f (e (e.symm x)))) = f x
        rw [e.apply_symm_apply, d.apply_symm_apply]
      map_add' := fun f g ↦ Hom.ext fun x ↦ map_add d _ _
      map_smul' := fun a f ↦ Hom.ext fun x ↦ map_smul d _ _ }

end ClassicalFPP.RationalComodule

