import Upq.LiftContractions

/-! # Reduction in filtration degree for Lemma 6.2 -/

noncomputable section
open Finset
namespace Upq.Kernel
variable {p n m r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Submodule ℂ V}
    {ρ : UEA p n →ₐ[ℂ] Module.End ℂ V}
variable (hs : CoefficientsStable (units ρ) S)
    (hf : ∀ x ∈ S, FixedUpper (units ρ) x)
    {x : V} (hx : x ∈ S)
include hs hf hx

theorem PBW.match_upper {u : UEA p n} (hu : u ∈ PBW.level r) (hw : FixedUpper ad u) :
    ∃ w ∈ PBW.level r, PBW.symbol r w = PBW.symbol r u ∧ ρ w x ∈ S := by
  have hc := External.vectorCovectors (PBW.homogeneous hu).erase
    (fun X ↦ by rw [erase_twice]) (PBW.erase_invariant hu hw)
  obtain ⟨v,hv,ev,sv⟩ := hc.lift hs
  obtain ⟨z,hz,ez,h0⟩ := (PBW.homogeneous hu).discard ρ (hf x hx)
  refine ⟨v+z,Submodule.add_mem _ hv hz,?_,?_⟩
  · funext X
    rw [map_add,Pi.add_apply,ev,ez]
    abel
  · rw [map_add,LinearMap.add_apply,h0,add_zero]
    exact sv _ hx

theorem PBW.fixed_mem_of_lift (h : Compact.LiftsUpperInvariants (ad (p := p) (q := n)))
    {u : UEA p n} (hu : u ∈ PBW.level r)
    (hw : FixedUpper (units ρ) (ρ u x)) : ρ u x ∈ S := by
  induction r generalizing u <;>
    obtain ⟨v,hv,ha,he⟩ := PBW.average_of_lift ρ h (hf x hx) hu hw <;>
    obtain ⟨w,hw',hsym,hm⟩ := PBW.match_upper hs hf hx hv ha
  · have hz := PBW.bottom (Submodule.sub_mem _ hw' hv) (by rw [map_sub,hsym,sub_self])
    rw [← he,← sub_eq_zero.mp hz]
    exact hm
  · rename_i r ih
    have hz := PBW.lower (Submodule.sub_mem _ hv hw') (by rw [map_sub,hsym,sub_self])
    have hk : FixedUpper (units ρ) (ρ (v-w) x) := by
      intro a b
      rw [map_sub,LinearMap.sub_apply,he,map_sub,hw,hf _ hm,sub_zero]
    have hr := ih hz hk
    rw [map_sub,LinearMap.sub_apply,he] at hr
    simpa using S.add_mem hr hm

theorem PBW.fixed_mem {u : UEA p n} (hu : u ∈ PBW.level r)
    (hw : FixedUpper (units ρ) (ρ u x)) : ρ u x ∈ S :=
  fixed_mem_of_lift hs hf hx (Compact.upper_reynolds (adjointRational p n)) hu hw

end Upq.Kernel
