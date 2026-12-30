import Upq.SingleShift

/-! # The two chains in (49) -/

namespace Upq.Angular
open Multiset
variable {D : Rows} {x y : Row} {a b : ℤ}

def Row.nextUpper (x : Row) : Row :=
  ⟨x.u+1,x.v,x.valid.trans (by omega)⟩

theorem Extreme.forward (he : Extreme x D) :
    Chain (x ::ₘ D) x.u (x.nextUpper ::ₘ D) D.card := by
  have hh : slot (x.γ+1) (x.u+1) = x.nextUpper := by
    apply slot_of_γ (x := x.nextUpper)
    simp [Row.nextUpper,Row.γ]
    omega
  have h₁ (b) (hb : slot b x.u ∈ D) : b ≤ x.γ := by
    have hu := le_antisymm (he.1 _ hb) (slot_bounds b x.u).2
    simpa using he.2 _ hb hu
  have h₂ (b) (hb : slot b (x.u+1) ∈ D) : x.γ < b := by
    have hv := (slot_bounds b (x.u+1)).2.trans (he.1 _ hb)
    omega
  simpa only [slot_of_γ (x := x) rfl,hh] using Chain.single h₁ h₂

theorem Extreme.backward (he : Extreme x D) :
    Chain (x.nextUpper.dual ::ₘ dual D) (-(x.u+1)) (x.dual ::ₘ dual D) D.card := by
  let b := -(x.γ+1)
  let a := -(x.u+1)
  have h₁ (c) (hc : slot c a ∈ dual D) : c ≤ b := by
    have hy : (slot c a).dual ∈ D := by simpa using dual_mem.mpr hc
    have hu : -(slot c a).v ≤ x.u := he.1 _ hy
    have hv := (slot_bounds c a).1
    unfold a at *
    omega
  have h₂ (c) (hc : slot c (a+1) ∈ dual D) : b < c := by
    have hy : (slot c (a+1)).dual ∈ D := by simpa using dual_mem.mpr hc
    have hu : -(slot c (a+1)).v ≤ x.u := he.1 _ hy
    have hv := (slot_bounds c (a+1)).1
    have heq : -(slot c (a+1)).v = x.u := by unfold a at *; omega
    have hh := he.2 _ hy heq
    rw [Row.dual_γ,slot_γ] at hh
    unfold b
    omega
  have hv := x.valid
  have heq : slot b a = x.nextUpper.dual := by
    ext <;> simp [a,b,slot,pair,Row.γ,Row.nextUpper,Row.dual] <;> omega
  have heq' : slot (b+1) (a+1) = x.dual := by
    ext <;> simp [a,b,slot,pair,Row.γ,Row.dual] <;> omega
  simpa only [heq,heq',dual_card] using Chain.single h₁ h₂

end Upq.Angular
