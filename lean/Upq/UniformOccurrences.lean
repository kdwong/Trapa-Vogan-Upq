import Upq.Radii
import Upq.EndpointCounts

/-! # Counts and radii in a single angular block -/

namespace Upq.Angular
open Multiset
variable {b s : ℤ} {D : Rows}

theorem Uniform.atMost (h : Uniform b D) : AtMost b D := fun x hx ↦ (h x hx).le

theorem Uniform.upper_count (h : Uniform b D) (hs : b ≤ 2*s) :
    (D.map Row.u).count s = D.count (slot b s) := by
  induction D using Multiset.induction_on with
  | empty => rfl
  | cons x D ih =>
    have hk : slot b s = x ↔ s = x.u := by
      constructor
      · intro he
        rw [← he,slot_upper hs]
      · intro he
        rw [he,slot_of_γ (h x (mem_cons_self _ _))]
    rw [map_cons,count_cons,count_cons,ih (fun y hy ↦ h y (mem_cons_of_mem hy)),if_congr hk rfl rfl]

theorem Uniform.lower_count (h : Uniform b D) (hs : b ≤ 2*s) :
    (D.map Row.v).count s = if b = 2*s then D.count (slot b s) else 0 := by
  by_cases he : b = 2*s
  · rw [if_pos he,← h.upper_count hs]
    induction D using Multiset.induction_on with
    | empty => rfl
    | cons x D ih =>
      have hh := h x (mem_cons_self _ _)
      unfold Row.γ at hh
      have hk : s = x.v ↔ s = x.u := by omega
      rw [map_cons,map_cons,count_cons,count_cons,ih (fun y hy ↦ h y (mem_cons_of_mem hy)),if_congr hk rfl rfl]
  · rw [if_neg he,count_eq_zero]
    intro hm
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hm
    have hh := h x hx
    have := x.valid
    unfold Row.γ at hh
    omega

theorem Uniform.occurs_eq (h : Uniform b D) (hs : b < 2*s) :
    occurrences D s = D.count (slot b s) := by
  rw [Angular.occurrences,h.upper_count hs.le,h.lower_count hs.le,if_neg hs.ne,add_zero]

theorem Uniform.capacity_eq (h : Uniform b D) (hs : b ≤ 2*s) :
    capacity D b s = occurrences D s / 2 := by
  rw [Angular.capacity,Angular.occurrences,h.upper_count hs,h.lower_count hs]
  split <;> omega

theorem Uniform.paired (h : Uniform b D)
    (h₁ : ∀ s : ℤ, b+1 < 2*s → occurrences D s ≤ occurrences D (s-1)+1)
    (h₂ : ∀ s : ℤ, b+1 < 2*s → occurrences D s = occurrences D (s-1)+1 →
      Odd (occurrences D s)) : PairedCounts D b := by
  intro u hu
  rw [h.capacity_eq hu,h.capacity_eq (show b ≤ 2*(u+1) by omega)]
  have he := h₁ (u+1) (by omega)
  rw [add_sub_cancel_right] at he
  rcases he.eq_or_lt with hh|hh
  · have ho := Nat.odd_iff.mp (h₂ (u+1) (by omega) (by simpa using hh))
    omega
  · omega

end Upq.Angular
