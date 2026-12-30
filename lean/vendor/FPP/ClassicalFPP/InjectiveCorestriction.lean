import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleProduct
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

variable {C D U V : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing D] [HopfAlgebra ℂ D]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Inflation of a rational representation along the coordinate coalgebra map. -/
@[instance_reducible] def corestrictRationalComodule (φ : C →ₗc[ℂ] D)
    (c : TauCeti.Comodule ℂ C U) : TauCeti.Comodule ℂ D U :=
  letI := c
  Corestrict φ

/-- An injective coordinate coalgebra map preserves and reflects colinearity. -/
theorem corestrict_colinear_iff (φ : C →ₗc[ℂ] D) (hφ : Function.Injective φ)
    (c : TauCeti.Comodule ℂ C U) (d : TauCeti.Comodule ℂ C V) (f : U →ₗ[ℂ] V) :
    (f.rTensor D).comp (corestrictRationalComodule φ c).coact =
      (corestrictRationalComodule φ d).coact.comp f ↔
      (f.rTensor C).comp c.coact = d.coact.comp f := by
  let _ := c
  let _ := d
  let _ := corestrictRationalComodule φ c
  let _ := corestrictRationalComodule φ d
  constructor
  · intro h
    apply LinearMap.ext
    intro u
    apply TensorProduct.map_injective_of_flat_flat LinearMap.id φ.toLinearMap
      Function.injective_id hφ
    have he := LinearMap.congr_fun h u
    change TensorProduct.map f LinearMap.id
      (TensorProduct.map LinearMap.id φ.toLinearMap (c.coact u)) =
        TensorProduct.map LinearMap.id φ.toLinearMap (d.coact (f u)) at he
    simpa only [LinearMap.comp_apply, LinearMap.rTensor_def, TensorProduct.map_map,
      LinearMap.id_comp, LinearMap.comp_id] using he
  · intro h
    exact (corestrictHom φ (⟨f, h⟩ : Hom ℂ C U V)).map_coact

/-- Inflation along an injective coordinate map leaves the rational Hom space unchanged. -/
def corestrictHomEquiv_of_injective (φ : C →ₗc[ℂ] D) (hφ : Function.Injective φ)
    (c : TauCeti.Comodule ℂ C U) (d : TauCeti.Comodule ℂ C V) :
    letI := c; letI := d
    Hom ℂ C U V ≃ₗ[ℂ]
      (letI := corestrictRationalComodule φ c
       letI := corestrictRationalComodule φ d
       Hom ℂ D U V) := by
  let _ := c
  let _ := d
  let _ := corestrictRationalComodule φ c
  let _ := corestrictRationalComodule φ d
  exact
    { toFun := corestrictHom φ
      invFun := fun f => ⟨f.toLinearMap,
        (corestrict_colinear_iff φ hφ c d f.toLinearMap).mp f.map_coact⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The same underlying subspace is invariant before and after inflation
along an injective coordinate map. -/
theorem corestrict_stable_iff (φ : C →ₗc[ℂ] D) (hφ : Function.Injective φ)
    (c : TauCeti.Comodule ℂ C U) (S : Submodule ℂ U) :
    (∀ u ∈ S, (corestrictRationalComodule φ c).coact u ∈
      LinearMap.range (S.subtype.rTensor D)) ↔
    ∀ u ∈ S, c.coact u ∈ LinearMap.range (S.subtype.rTensor C) := by
  have hex : Function.Exact S.subtype S.mkQ := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mkQ]
  let q := φ.toLinearMap.lTensor (U ⧸ S)
  have hq : Function.Injective q :=
    TensorProduct.map_injective_of_flat_flat LinearMap.id φ.toLinearMap
      Function.injective_id hφ
  have he (u : U) : (S.mkQ.rTensor D) ((corestrictRationalComodule φ c).coact u) =
      q ((S.mkQ.rTensor C) (c.coact u)) := by
    change TensorProduct.map S.mkQ LinearMap.id
      (TensorProduct.map LinearMap.id φ.toLinearMap (c.coact u)) =
        TensorProduct.map LinearMap.id φ.toLinearMap
          (TensorProduct.map S.mkQ LinearMap.id (c.coact u))
    simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
  constructor
  · intro h u hu
    apply (Module.Flat.rTensor_exact C hex (c.coact u)).mp
    apply hq
    rw [← he, map_zero]
    exact (Module.Flat.rTensor_exact D hex _).mpr (h u hu)
  · intro h u hu
    apply (Module.Flat.rTensor_exact D hex _).mp
    rw [he, (Module.Flat.rTensor_exact C hex _).mpr (h u hu), map_zero]

/-- Inflation along an injective coordinate map identifies the full lattices
of rational invariant subspaces, retaining their underlying subspaces. -/
def corestrictSubcomoduleOrderIso (φ : C →ₗc[ℂ] D) (hφ : Function.Injective φ)
    (c : TauCeti.Comodule ℂ C U) :
    letI := c; letI := corestrictRationalComodule φ c
    TauCeti.Subcomodule ℂ C U ≃o TauCeti.Subcomodule ℂ D U := by
  let _ := c
  let _ := corestrictRationalComodule φ c
  exact
    { toFun := fun S => TauCeti.Subcomodule.ofSubmodule S.toSubmodule
        ((corestrict_stable_iff φ hφ c S.toSubmodule).mpr (fun _ hu => S.coact_mem hu))
      invFun := fun S => TauCeti.Subcomodule.ofSubmodule S.toSubmodule
        ((corestrict_stable_iff φ hφ c S.toSubmodule).mp (fun _ hu => S.coact_mem hu))
      left_inv := fun _ => SetLike.ext fun _ => Iff.rfl
      right_inv := fun _ => SetLike.ext fun _ => Iff.rfl
      map_rel_iff' := Iff.rfl }

end ClassicalFPP
