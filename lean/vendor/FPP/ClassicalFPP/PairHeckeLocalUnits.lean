import SharedGK.Modules.Basic
import ClassicalFPP.PairHecke
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ε" => (Coalgebra.counit (R := ℂ) : C →ₗ[ℂ] ℂ)
local notation "e" => CompactHecke.localUnit D hD

private theorem localUnit_eventually_counit_fg (W : Submodule ℂ C) (hW : W.FG) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → ∀ x ∈ W, (e t : C⋆) x = ε x := by
  classical
  obtain ⟨v, hv⟩ := hW
  choose S hS using CompactHecke.localUnit_eventually_counit D hD
  refine ⟨v.biUnion S, fun t ht x hx ↦ ?_⟩
  let φ := (e t : C⋆).ofConv - ε
  have hs : W ≤ LinearMap.ker φ := by
    rw [← hv]
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (hS y t (fun i hi ↦ ht (Finset.mem_biUnion.mpr ⟨y, hy, hi⟩)))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs hx))

private theorem coefficient_localUnit_mul (a : C) (f : ℛ) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      coefficientMap D hD hfin (e t) a * f = ε a • f := by
  obtain ⟨s, hs⟩ := f.property
  let W := s.sup (fun i ↦ (D i).toSubmodule)
  let A := LinearMap.mul ℂ C a
  have hW : W.FG := Submodule.fg_finset_sup s _ fun i _ ↦
    (Submodule.fg_iff_finiteDimensional _).mpr (hfin i)
  obtain ⟨p, hp⟩ := localUnit_eventually_counit_fg D hD (W.map A) (hW.map A)
  refine ⟨p, fun t ht ↦ ?_⟩
  apply Subtype.ext
  change CompactHecke.multiplyCoefficient (e t : C⋆) a * (f : C⋆) = ε a • (f : C⋆)
  have h := CompactHecke.mul_eq_of_left_eq_on D hD s hs
    (CompactHecke.multiplyCoefficient (e t : C⋆) a) (ε a • (1 : C⋆)) (by
      intro i hi y hy
      have hy' := (Finset.le_sup (f := fun j ↦ (D j).toSubmodule) hi) hy
      change (e t : C⋆) (a * y) = ε a * ε y
      exact (hp t ht _ (Submodule.mem_map_of_mem hy')).trans
        ((Bialgebra.counitAlgHom ℂ C).map_mul a y))
  simpa only [smul_mul_assoc, one_mul] using h

variable (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ρ" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "c" => coefficientMap D hD hfin
local notation "θ" => ofTensor D hD hfin P hP
local notation "H" => (weakAlgebra D hD hfin P hP : Type _)
local notation "L" => algebra D hD hfin P hP
local notation "q" => quotient D hD hfin P hP

private theorem enveloping_counit_of_sum {u : 𝕌} {s : Finset (𝕌 × C)}
    (hs : ρ u = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) : u = ∑ i ∈ s, ε i.2 • i.1 := by
  let _ := EnvelopingCoaction.comodule P.adjoint hP
  let E := (TensorProduct.rid ℂ 𝕌).toLinearMap.comp (LinearMap.lTensor 𝕌 ε)
  calc
    u = E (ρ u) := by
      symm
      change (TensorProduct.rid ℂ 𝕌) (LinearMap.lTensor 𝕌 ε (TauCeti.Comodule.coact (C := C) u)) = u
      rw [TauCeti.Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]
    _ = _ := by
      rw [hs, map_sum]
      simp only [E, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]

/-- The enveloping action on ordered tensors is recovered from compact local identities. -/
theorem exists_weak_mul_tmul_left (u v : 𝕌) (f : ℛ) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      θ (u ⊗ₜ[ℂ] e t) * θ (v ⊗ₜ[ℂ] f) = θ ((u * v) ⊗ₜ[ℂ] f) := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (ρ v)
  choose S hS using fun k : 𝕌 × C ↦ coefficient_localUnit_mul D hD hfin k.2 f
  refine ⟨s.biUnion S, fun t ht ↦ ?_⟩
  have he (i : 𝕌 × C) (hi : i ∈ s) : c (e t) i.2 * f = ε i.2 • f :=
    hS i t (fun j hj ↦ ht (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))
  let J : 𝕌 →ₗ[ℂ] 𝕌 ⊗[ℂ] ℛ :=
    ((TensorProduct.mk ℂ 𝕌 ℛ).flip f).comp (LinearMap.mul ℂ 𝕌 u)
  have h := congrArg J (enveloping_counit_of_sum P hP hs)
  rw [map_sum] at h
  have hm := HeckeOperators.tensorOperator_tmul_apply (C := C) (R := ℛ) ρ c u v (e t) f s hs
  rw [← ofTensor_mul, hm]
  apply congrArg θ
  calc
    _ = ∑ i ∈ s, J (ε i.2 • i.1) := Finset.sum_congr rfl fun i hi ↦ by
      rw [he i hi]
      change (u * i.1) ⊗ₜ[ℂ] (ε i.2 • f) = (u * (ε i.2 • i.1)) ⊗ₜ[ℂ] f
      rw [mul_smul_comm, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = _ := h.symm

/-- The formula for enveloping multiplication passes to the differential quotient. -/
theorem exists_mul_tmul_left (u v : 𝕌) (f : ℛ) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      q (θ (u ⊗ₜ[ℂ] e t)) * q (θ (v ⊗ₜ[ℂ] f)) = q (θ ((u * v) ⊗ₜ[ℂ] f)) := by
  obtain ⟨s, hs⟩ := exists_weak_mul_tmul_left D hD hfin P hP u v f
  exact ⟨s, fun t ht ↦ (map_mul q _ _).symm.trans (congrArg (fun x : H ↦ q x) (hs t ht))⟩


/-- Compact local identities are eventually left identities on ordered Hecke tensors. -/
theorem exists_weak_left_localUnit (x : H) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → θ (1 ⊗ₜ[ℂ] e t) * x = x := by
  obtain ⟨z, rfl⟩ := ofTensor_surjective D hD hfin P hP x
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ ↦ by simp only [map_zero, mul_zero]⟩
  | add z w hz hw =>
    obtain ⟨s, hs⟩ := hz
    obtain ⟨t, ht⟩ := hw
    exact ⟨s ∪ t, fun u hu ↦ by
      simp only [map_add, mul_add, hs u (Finset.subset_union_left.trans hu), ht u (Finset.subset_union_right.trans hu)]⟩
  | tmul u f =>
    simpa only [one_mul] using exists_weak_mul_tmul_left D hD hfin P hP 1 u f

/-- The compact idempotents give a directed family of left identities in the differential quotient. -/
theorem exists_left_localUnit (x : L) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → q (θ (1 ⊗ₜ[ℂ] e t)) * x = x := by
  obtain ⟨z, rfl⟩ := quotient_surjective D hD hfin P hP x
  obtain ⟨s, hs⟩ := exists_weak_left_localUnit D hD hfin P hP z
  refine ⟨s, fun t ht ↦ ?_⟩
  exact (map_mul q (θ (1 ⊗ₜ[ℂ] e t)) z).symm.trans (congrArg (fun x : H ↦ q x) (hs t ht))

end ClassicalFPP.PairHecke
