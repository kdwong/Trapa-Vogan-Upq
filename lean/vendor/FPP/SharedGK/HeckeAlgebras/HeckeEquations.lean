import SharedGK.Modules.Basic
import SharedGK.HeckeAlgebras.HeckeRecovery
import SharedGK.HeckeAlgebras.HeckeAction

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke.Raw

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ℋ" => algebra D hD hfin P hP
local notation "j" => tensorQuotient D hD hfin P hP
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "π" => action D hD hfin hP

section Intertwining

variable {V W : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (cV : TauCeti.Comodule ℂ C V) (hσ : P.Equations cV σ)
  (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (cW : TauCeti.Comodule ℂ C W) (hτ : P.Equations cW τ)

theorem pairAction_tmul_apply (u : 𝕌) (f : ℛ) (x : V) :
    π σ cV hσ (j (u ⊗ₜ[ℂ] f)) x =
      UniversalEnvelopingAlgebra.lift ℂ σ u
        (LinearMap.tensorComponent (f : C⋆).ofConv (cV.coact x)) :=
  LinearMap.congr_fun (action_tmul D hD hfin hP σ cV hσ u f) x

theorem pairAction_compact_apply (f : ℛ) (x : V) :
    π σ cV hσ (j (1 ⊗ₜ[ℂ] f)) x = LinearMap.tensorComponent (f : C⋆).ofConv (cV.coact x) := by
  rw [pairAction_tmul_apply, map_one, Module.End.one_apply]

private theorem pairAction_lie_of_fixed (z : g) (x : V) (f : ℛ)
    (hf : π σ cV hσ (j (1 ⊗ₜ[ℂ] f)) x = x) :
    π σ cV hσ (j (UniversalEnvelopingAlgebra.ι ℂ z ⊗ₜ[ℂ] f)) x = σ z x := by
  rw [pairAction_tmul_apply, UniversalEnvelopingAlgebra.lift_ι_apply, ← pairAction_compact_apply D hD hfin hP σ cV hσ, hf]

/-- Intertwining the Hecke actions is equivalent to intertwining the actions of the algebraic pair. -/
theorem action_intertwines_iff (F : V →ₗ[ℂ] W) :
    (∀ (k : ℋ) (x : V), F (π σ cV hσ k x) = π τ cW hτ k (F x)) ↔ 
      (∀ x v, F (σ x v) = τ x (F v)) ∧ cW.coact ∘ₗ F = (F.rTensor C) ∘ₗ cV.coact := by
  refine ⟨?_, fun hf ↦ action_intertwines D hD hfin hP σ cV hσ F hf⟩
  intro hF
  constructor
  · intro z x
    obtain ⟨s, hs⟩ := exists_localUnit_pairAction D hD hfin hP σ cV hσ x
    let f := CompactHecke.localUnit D hD s
    have hx : π σ cV hσ (j (1 ⊗ₜ[ℂ] f)) x = x := hs s Finset.Subset.rfl
    have hy : π τ cW hτ (j (1 ⊗ₜ[ℂ] f)) (F x) = F x :=
      (hF (j (1 ⊗ₜ[ℂ] f)) x).symm.trans (congrArg F hx)
    exact (congrArg F (pairAction_lie_of_fixed D hD hfin hP σ cV hσ z x f hx).symm).trans
      ((hF _ x).trans (pairAction_lie_of_fixed D hD hfin hP τ cW hτ z (F x) f hy))
  · apply LinearMap.ext
    intro x
    change cW.coact (F x) = TensorProduct.map F LinearMap.id (cV.coact x)
    apply CompactHecke.tensor_eq_of_compact_components D hD
    intro f
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, ← pairAction_compact_apply D hD hfin hP τ cW hτ,
      ← pairAction_compact_apply D hD hfin hP σ cV hσ]
    exact (hF _ x).symm

end Intertwining

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (a : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ V)
  (ha : ∀ (x : V), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    a (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) x = x)

local notation "σrec" => recoveredLieAction D hD hfin P hP a ha
local notation "πrec" => action D hD hfin hP (σrec) (compactCoaction D hD hfin P hP a ha)
  (recovered_equations D hD hfin P hP a ha)
local notation "E" => envelopingRepresentation D hD hfin P hP a ha

/-- Recovering the pair actions and then forming their Hecke action gives back the original action. -/
theorem recovered_action : πrec = a := by
  have hE : UniversalEnvelopingAlgebra.lift ℂ (σrec) = E := by
    apply EnvelopingCoaction.algHom_ext_ι
    intro z
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have ht (u : 𝕌) (f : ℛ) : πrec (j (u ⊗ₜ[ℂ] f)) = a (j (u ⊗ₜ[ℂ] f)) := by
    apply LinearMap.ext
    intro x
    rw [pairAction_tmul_apply, hE]
    have hc := compactCoaction_component D hD hfin P hP a ha f x
    exact (congrArg (E u) hc).trans (envelopingRepresentation_compact D hD hfin P hP a ha u f x)
  let l : ℋ →ₗ[ℂ] Module.End ℂ V :=
    { toFun := πrec, map_add' := map_add (πrec), map_smul' := map_smul (πrec) }
  let m : ℋ →ₗ[ℂ] Module.End ℂ V :=
    { toFun := a, map_add' := map_add a, map_smul' := map_smul a }
  have h : l.comp (j) = m.comp (j) := TensorProduct.ext' ht
  have hs : Function.Surjective (j) :=
    (quotient_surjective D hD hfin P hP).comp (ofTensor_surjective D hD hfin P hP)
  apply NonUnitalAlgHom.ext
  exact fun k ↦ (congrArg l (Classical.choose_spec (hs k))).symm.trans
    ((LinearMap.congr_fun h (Classical.choose (hs k))).trans (congrArg m (Classical.choose_spec (hs k))))

end ClassicalFPP.PairHecke.Raw
