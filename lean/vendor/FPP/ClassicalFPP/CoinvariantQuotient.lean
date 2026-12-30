import ClassicalFPP.CompactCoinvariants

noncomputable section

open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

variable {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]

private theorem map_coinvariantRelations (F : Hom ℂ B V W) (hF : Function.Surjective F.toLinearMap) :
    (coinvariantRelations B V).map F.toLinearMap = coinvariantRelations B W := by
  simp only [coinvariantRelations, Submodule.map_iSup]
  congr 1
  funext a
  rw [← LinearMap.range_comp]
  have ha (v : V) : F.toLinearMap (comoduleAction V a v) = comoduleAction W a (F.toLinearMap v) := by
    simp only [comoduleAction_apply, coactComponent_apply]
    change F ((LinearMap.tensorComponent a.ofConv) (coact v)) =
      (LinearMap.tensorComponent a.ofConv) (coact (F v))
    rw [← F.map_coact_apply, LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  have he : F.toLinearMap.comp (comoduleAction V a - a (1 : B) • LinearMap.id) =
      (comoduleAction W a - a (1 : B) • LinearMap.id).comp F.toLinearMap := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, map_sub, ha]
  rw [he, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hF)]

/-- A surjective comodule map whose kernel lies in the coinvariant relations induces
an isomorphism on rational coinvariants. -/
def coinvariantEquivOfSurjective (F : Hom ℂ B V W) (hF : Function.Surjective F.toLinearMap)
    (hker : LinearMap.ker F.toLinearMap ≤ coinvariantRelations B V) :
    RationalCoinvariants (C := B) (V := V) ≃ₗ[ℂ] RationalCoinvariants (C := B) (V := W) := by
  refine LinearEquiv.ofBijective (coinvariantMap F) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨v, rfl⟩ := (coinvariantRelations B V).mkQ_surjective x
    rw [coinvariantMap_mkQ] at hx
    have hv : F.toLinearMap v ∈ coinvariantRelations B W :=
      (Submodule.ker_mkQ _).le (LinearMap.mem_ker.mpr hx)
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    have h : (coinvariantRelations B W).comap F.toLinearMap = coinvariantRelations B V := by
      rw [← map_coinvariantRelations F hF, Submodule.comap_map_eq_self hker]
    rw [← h]
    exact hv
  · intro y
    obtain ⟨w, rfl⟩ := (coinvariantRelations B W).mkQ_surjective y
    obtain ⟨v, rfl⟩ := hF w
    exact ⟨(coinvariantRelations B V).mkQ v, coinvariantMap_mkQ F v⟩

@[simp] theorem coinvariantEquivOfSurjective_mkQ (F : Hom ℂ B V W)
    (hF : Function.Surjective F.toLinearMap)
    (hker : LinearMap.ker F.toLinearMap ≤ coinvariantRelations B V) (v : V) :
    coinvariantEquivOfSurjective F hF hker ((coinvariantRelations B V).mkQ v) =
      (coinvariantRelations B W).mkQ (F.toLinearMap v) := rfl

end ClassicalFPP.CompactHecke
