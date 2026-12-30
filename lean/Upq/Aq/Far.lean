import Upq.Aq.MovingBand

/-! # Separation of a translated column and a finite induction bound -/

namespace Upq.Angular
open Multiset
variable {D S : Rows} {t x z : ℤ}

@[simp] theorem ends_add (D S : Rows) :
    endpoints (D + S) = endpoints D + endpoints S := by
  simp only [endpoints,map_add]
  ac_rfl

theorem Run.end_mem (h : Run D t x) (ht : t ≤ z) (hx : z ≤ x) : z ∈ endpoints D := by
  induction h with
  | nil => omega
  | step _ _ ih =>
    rw [ends_slot,mem_cons,mem_cons]
    exact ht.eq_or_lt.imp Eq.symm (fun e ↦ .inr (ih (by omega) hx))

end Upq.Angular

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}


theorem labels_le (h : Reach D c.lo c.hi) : c.labels ≤ endpoints D := by
  obtain ⟨S,hs,hS⟩ := h
  obtain ⟨R,rfl⟩ := Multiset.le_iff_exists_add.mp hs
  rw [ends_add]
  apply le_trans _ le_self_add
  apply Multiset.le_iff_count.mpr
  intro z
  by_cases hz : z ∈ c.labels
  · have he := Band.mem_labels.mp hz
    have hh := count_pos.mpr (hS.end_mem he.1 he.2)
    exact le_trans (Multiset.nodup_iff_count_le_one.mp (string_nodup _ _) z) hh
  · simp [hz]

def Far (D : Rows) (c : Band) : Prop := ∃ E : Multiset ℤ,
  endpoints D = c.labels + E ∧ (∀ z ∈ E, z+1 < c.lo) ∧ Below (2*c.lo) D

/-- A bound on the number of remaining translations if the length stays fixed. -/
def Margin (D : Rows) (c : Band) (n : ℕ) : Prop := ∃ E : Multiset ℤ,
  endpoints D = c.labels + E ∧ (∀ z ∈ E, z+1 < c.lo+n) ∧ Below (2*c.lo+n) D

theorem Margin.zero (h : Margin D c 0) : Far D c := by simpa [Margin,Far] using h

theorem margin_exists (h : Reach D c.lo c.hi) : ∃ n, Margin D c n := by
  obtain ⟨E,he⟩ := Multiset.le_iff_exists_add.mp (labels_le h)
  obtain ⟨a,ha⟩ : ∃ a : ℤ, ∀ z ∈ E, z ≤ a := by
    by_cases h : E = 0
    · exact ⟨0,by simp [h]⟩
    obtain ⟨a,_,ha⟩ := exists_max_image (fun x ↦ x) h
    exact ⟨a,ha⟩
  obtain ⟨b,hb⟩ : ∃ b, AtMost b D := by
    by_cases h : D = 0
    · exact ⟨0,by simp [AtMost,h]⟩
    obtain ⟨u,_,hu⟩ := first_row h
    exact ⟨_,hu⟩
  exact ⟨(max (a+2-c.lo) (b+1-2*c.lo)).toNat,E,he,
    fun z hz ↦ by have := ha _ hz; omega,fun v hv ↦ by have := hb _ hv; omega⟩

theorem Margin.next {n : ℕ} (h : Margin D c (n+1)) (hm : Step D c.lo c.hi S) :
    Margin S c.up n := by
  obtain ⟨E,he,hu,hb⟩ := h
  refine ⟨E,?_,fun z hz ↦ by have := hu _ hz; simp only [Band.up]; omega,?_⟩
  · apply add_left_cancel (a := c.labels)
    rw [add_comm c.labels (endpoints S),moved_labels hm,he]
    ac_rfl
  · obtain ⟨r,hr,_⟩ := hm
    have ha : AtMost (2*c.lo+n) D := fun _ hv ↦ by have := hb _ hv; omega
    intro v hv
    have := hr.angular ha _ hv
    simp only [Band.up]
    omega

end Upq.Aq
