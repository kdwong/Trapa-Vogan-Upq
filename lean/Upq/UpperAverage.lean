import Upq.Symbols
import Upq.UpperReynolds

/-! # An upper-invariant operator of the same filtration degree -/

noncomputable section
open Finset
namespace Upq.Kernel
variable {p n m r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : UEA p n →ₐ[ℂ] Module.End ℂ V) {v : V}

def atVector (v : V) : UEA p n →ₗ[ℂ] V where
  toFun u := ρ u v
  map_add' u w := by rw [map_add,LinearMap.add_apply]
  map_smul' c u := by rw [map_smul,LinearMap.smul_apply]; rfl

theorem action_on_fixed (hv : FixedUpper (units ρ) v) (a b : Fin p) (u : UEA p n) :
    atVector ρ v (ad (.inl a) (.inl b) u) = units ρ (.inl a) (.inl b) (ρ u v) := by
  change ρ (ad _ _ u) v = _
  rw [ad_apply,map_sub,map_mul,map_mul,LinearMap.sub_apply,
    Module.End.mul_apply,Module.End.mul_apply]
  change _ - ρ u (units ρ _ _ v) = _
  rw [hv,map_zero,sub_zero]
  rfl

theorem PBW.average_of_lift (h : Compact.LiftsUpperInvariants (ad (p := p) (q := n)))
    (hv : FixedUpper (units ρ) v) {u : UEA p n} (hu : u ∈ PBW.level r)
    (hw : FixedUpper (units ρ) (ρ u v)) :
    ∃ w ∈ PBW.level r, FixedUpper ad w ∧ ρ w v = ρ u v := by
  let N := PBW.level r ⊓ LinearMap.ker (atVector ρ v)
  have hs (a b : Fin p) (x : UEA p n) (hx : x ∈ N) : ad (.inl a) (.inl b) x ∈ N := by
    have he : ρ x v = 0 := hx.2
    exact ⟨PBW.ad_level hx.1 _ _,(action_on_fixed ρ hv a b x).trans (by rw [he,map_zero])⟩
  obtain ⟨w,ha,hb⟩ := h N hs u
    (fun a b ↦ ⟨PBW.ad_level hu _ _,(action_on_fixed ρ hv a b u).trans (hw a b)⟩)
  have he : ρ (u-w) v = 0 := hb.2
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at he
  exact ⟨w,by simpa using (PBW.level r).sub_mem hu hb.1,ha,he.symm⟩

theorem PBW.average (hv : FixedUpper (units ρ) v) {u : UEA p n} (hu : u ∈ PBW.level r)
    (hw : FixedUpper (units ρ) (ρ u v)) :
    ∃ w ∈ PBW.level r, FixedUpper ad w ∧ ρ w v = ρ u v :=
  average_of_lift ρ (Compact.upper_reynolds (adjointRational p n)) hv hu hw

end Upq.Kernel
