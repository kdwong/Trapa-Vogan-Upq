import SharedGK.Modules.Basic
import ClassicalFPP.PairHeckeEnveloping

noncomputable section

open WithConv TauCeti.Comodule
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {C ι g : Type*} {V : Type v} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ℋ" => algebra D hD hfin P hP
local notation "ℋw" => (weakAlgebra D hD hfin P hP : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "θ" => ofTensor D hD hfin P hP
local notation "q" => quotient D hD hfin P hP
local notation "j" => tensorQuotient D hD hfin P hP
local notation "adjU" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "c" => coefficientMap D hD hfin

/-- The ordered multiplication formula in the pair Hecke quotient. -/
theorem quotient_mul_tmul (u w : 𝕌) (f k : ℛ) (s : Finset (𝕌 × C))
    (hs : adjU w = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    j (u ⊗ₜ[ℂ] f) * j (w ⊗ₜ[ℂ] k) = ∑ i ∈ s, j ((u * i.1) ⊗ₜ[ℂ] (c f i.2 * k)) := by
  let z := HeckeOperators.tensorOperator (R := ℛ) adjU c (u ⊗ₜ[ℂ] f) (w ⊗ₜ[ℂ] k)
  have h := HeckeOperators.tensorOperator_tmul_apply (C := C) (R := ℛ) adjU c u w f k s hs
  calc
    _ = j z := (map_mul q _ _).symm.trans
      (congrArg (fun x : ℋw ↦ q x) (ofTensor_mul D hD hfin P hP _ _).symm)
    _ = j (∑ i ∈ s, (u * i.1) ⊗ₜ[ℂ] (c f i.2 * k)) := congrArg (j) h
    _ = _ := map_sum (j) _ _

variable (a : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ V)
  (ha : ∀ (v : V), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    a (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) v = v)

local notation "E" => envelopingRepresentation D hD hfin P hP a ha
set_option quotPrecheck false in
local notation "r" => (compactCoaction D hD hfin P hP a ha).coact
local notation "e" => CompactHecke.localUnit D hD

section Covariance

attribute [local irreducible] tensorQuotient envelopingRepresentation compactCoaction

private theorem ordered_action_sum (u : 𝕌) (f : ℛ) (v : V) (s : Finset (𝕌 × C))
    (hs : adjU u = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    a (j (1 ⊗ₜ[ℂ] f)) (E u v) =
      ∑ i ∈ s, E i.1 (a (j (1 ⊗ₜ[ℂ] c f i.2)) v) := by
  obtain ⟨t, ht⟩ := ha v
  have hv := ht t Finset.Subset.rfl
  have hu := envelopingRepresentation_apply D hD hfin P hP a ha u v t hv
  have hp := quotient_mul_tmul D hD hfin P hP 1 u f (e t) s hs
  have hc (w : 𝕌) (k : ℛ) :
      j (w ⊗ₜ[ℂ] k) * j (1 ⊗ₜ[ℂ] e t) = j (w ⊗ₜ[ℂ] (k * e t)) := by
    simpa only [tensorQuotient, LinearMap.coe_mk, AddHom.coe_mk] using
      quotient_mul_compact_tmul D hD hfin P hP w k (e t)
  let L : ℋ →ₗ[ℂ] Module.End ℂ V := { toFun := a, map_add' := map_add a, map_smul' := map_smul a }
  let F := (LinearMap.applyₗ (R := ℂ) v).comp L
  calc
    _ = a (j (1 ⊗ₜ[ℂ] f) * j (u ⊗ₜ[ℂ] e t)) v :=
      (congrArg (a (j (1 ⊗ₜ[ℂ] f))) hu).trans ((LinearMap.congr_fun (map_mul a _ _) v).symm)
    _ = ∑ i ∈ s, a (j (i.1 ⊗ₜ[ℂ] (c f i.2 * e t))) v := by
      have hsum : j (1 ⊗ₜ[ℂ] f) * j (u ⊗ₜ[ℂ] e t) =
          ∑ i ∈ s, j (i.1 ⊗ₜ[ℂ] (c f i.2 * e t)) := by simpa only [one_mul] using hp
      exact (congrArg F hsum).trans (map_sum F _ _)
    _ = _ := Finset.sum_congr rfl fun i _ ↦
      (congrArg F (hc i.1 (c f i.2)).symm).trans
        ((LinearMap.congr_fun (map_mul a _ _) v).trans
          ((congrArg (a (j (i.1 ⊗ₜ[ℂ] c f i.2))) hv).trans
            (envelopingRepresentation_compact D hD hfin P hP a ha i.1 (c f i.2) v).symm))


/-- The recovered enveloping action is equivariant for the compact coaction. -/
theorem reconstructed_covariance (u : 𝕌) (v : V) :
    r (E u v) = (TensorProduct.lift (E).toLinearMap).rTensor C
      (tensorCombine (adjU u ⊗ₜ[ℂ] r v)) := by
  apply CompactHecke.tensor_eq_of_compact_components D hD
  intro f
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (R := ℂ) (M := 𝕌) (N := C) (adjU u)
  have hc (k : C) : CompactHecke.contractCoefficient (f : C⋆) (r v) k =
      a (j (1 ⊗ₜ[ℂ] c f k)) v :=
    compactCoaction_component D hD hfin P hP a ha (c f k) v
  rw [compactCoaction_component, CompactHecke.contract_action, hs]
  simpa only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply, hc]
    using ordered_action_sum D hD hfin P hP a ha u f v s hs

end Covariance

/-- The Lie action underlying the recovered enveloping action. -/
def recoveredLieAction : g →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (E).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)

local notation "L" => recoveredLieAction D hD hfin P hP a ha

theorem recoveredLieAction_apply (x : g) (v : V) :
    L x v = E (UniversalEnvelopingAlgebra.ι ℂ x) v := rfl

private theorem recovered_covariance (x : g) (v : V) :
    r (L x v) = (TensorProduct.lift (L).toLinearMap).rTensor C
      (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] r v)) := by
  let i := (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ 𝕌).toLinearMap
  let A := TensorProduct.lift (E).toLinearMap
  have hA : A.comp (TensorProduct.map i (LinearMap.id : V →ₗ[ℂ] V)) =
      TensorProduct.lift (L).toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
  have hc := LinearMap.congr_fun
    (tensorCombine_natural (C := C) i (LinearMap.id : V →ₗ[ℂ] V))
    (P.adjoint.coact x ⊗ₜ[ℂ] r v)
  change (TensorProduct.map i LinearMap.id).rTensor C
      (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] r v)) = tensorCombine
        (TensorProduct.map (i.rTensor C) ((LinearMap.id : V →ₗ[ℂ] V).rTensor C)
          (P.adjoint.coact x ⊗ₜ[ℂ] r v)) at hc
  rw [TensorProduct.map_tmul, LinearMap.rTensor_id_apply] at hc
  rw [recoveredLieAction_apply]
  calc
    _ = A.rTensor C (tensorCombine (adjU (UniversalEnvelopingAlgebra.ι ℂ x) ⊗ₜ[ℂ] r v)) :=
      reconstructed_covariance D hD hfin P hP a ha _ _
    _ = A.rTensor C ((TensorProduct.map i LinearMap.id).rTensor C
        (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] r v))) := by
      rw [hc, EnvelopingCoaction.algebraMap_ι]
    _ = _ := by rw [← LinearMap.rTensor_comp_apply, hA]

/-- Reconstruction satisfies the two coefficient identities without any
choice of a group of points. -/
theorem recovered_equations :
    P.Equations (compactCoaction D hD hfin P hP a ha) (L) := by
  refine ⟨?_, ?_⟩
  · exact fun Y ↦ reconstructed_compact_differential D hD hfin P hP a ha Y
  · let _ := P.adjoint
    let _ := compactCoaction D hD hfin P hP a ha
    let _ := tensor ℂ C g V
    let A := TensorProduct.lift (L).toLinearMap
    refine ⟨{ toLinearMap := A, map_coact := ?_ }, rfl⟩
    apply TensorProduct.ext'
    intro x v
    change A.rTensor C ((tensor ℂ C g V).coact (x ⊗ₜ[ℂ] v)) = r (L x v)
    rw [tensor_coact, tensorCoact_tmul]
    exact (recovered_covariance D hD hfin P hP a ha x v).symm

end ClassicalFPP.PairHecke
