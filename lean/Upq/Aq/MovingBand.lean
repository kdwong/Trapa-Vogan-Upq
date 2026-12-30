import Upq.Aq.Bands
import Upq.Aq.CompactStrings
import Upq.EndpointProducts

/-! # The change of endpoints in Lemma 28.2 -/

namespace Upq.Angular
open Multiset
variable {D S : Rows} {b t x : ℤ} {u : Row} {r : ℕ}

@[simp] theorem ends_cons (u : Row) (D : Rows) :
    endpoints (u ::ₘ D) = u.u ::ₘ u.v ::ₘ endpoints D := by
  simp [endpoints,cons_add,add_cons,cons_swap]

theorem ends_slot (b t : ℤ) (D : Rows) :
    endpoints (slot b t ::ₘ D) = t ::ₘ (b-t) ::ₘ endpoints D := by
  rw [ends_cons]
  rcases le_total (b-t) t with h|h
  · simp [slot,pair,h]
  · simp [slot,pair,h,cons_swap]

theorem Chain.ends (h : Chain D t S r) :
    t ::ₘ endpoints S = stopLabel D t r ::ₘ endpoints D := by
  induction h with
  | nil t => simp [stopLabel]
  | @take D S t b r hb hh ih =>
    rw [stop_take,ends_slot,ends_slot,add_sub_add_right_eq_sub]
    rw [cons_swap (t+1),cons_swap t,ih,cons_swap t,cons_swap (b-t)]
    rw [cons_swap (b-t) t]
  | @pass D S u t r _ _ _ ih =>
    rw [stop_pass,ends_cons,ends_cons,cons_swap,cons_swap t,ih,cons_swap u.v (stopLabel _ _ _),cons_swap u.u (stopLabel _ _ _)]

end Upq.Angular

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}

def Band.length (c : Band) := (c.hi-c.lo+1).toNat
def Band.labels (c : Band) := string c.lo c.length

@[simp] theorem Band.cast_length (c : Band) : (c.length:ℤ) = c.hi-c.lo+1 :=
  Int.toNat_of_nonneg (by have := c.ok; omega)

theorem Band.length_pos (c : Band) : 0 < c.length := by
  have := c.cast_length
  have := c.ok
  omega

theorem Band.mem_labels : x ∈ c.labels ↔ c.lo ≤ x ∧ x ≤ c.hi := by
  rw [labels,mem_string,cast_length]
  omega

theorem Band.successor (c : Band) : c.lo ::ₘ c.up.labels = (c.hi+1) ::ₘ c.labels := by
  have hl : c.up.length = c.length := by simp [length,up]
  have h := string_split c.lo c.length 1
  have e : c.lo + (c.length:ℤ) = c.hi+1 := by rw [cast_length]; omega
  unfold labels
  rw [hl]
  have h₁ : string c.lo (c.length+1) = (c.hi+1) ::ₘ string c.lo c.length := by
    simp only [string,range_succ,map_cons,e]
  rw [← h₁,h,add_comm (string _ _) (string _ _)]
  simp [string,up]

theorem moved_labels (h : Step D c.lo c.hi S) :
    endpoints S + c.labels = c.up.labels + endpoints D := by
  obtain ⟨r,hr,he⟩ := h
  have hh := hr.ends
  rw [he] at hh
  apply (Multiset.cons_inj_right c.lo).mp
  rw [← cons_add,hh,← cons_add,c.successor,cons_add,cons_add,add_comm (endpoints D)]

end Upq.Aq
