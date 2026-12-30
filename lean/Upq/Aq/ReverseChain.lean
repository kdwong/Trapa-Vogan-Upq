import Upq.Aq.FinishChain

/-! # The inverse chain in Lemma 27.2 -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


theorem dual_slot_eq (b t : ℤ) : (slot b t).dual = slot (-b) (-t) := by
  ext <;> simp [slot,Row.dual,pair] <;> omega

theorem AtMost.reflect_bound (h : AtMost b D) : AtLeast (-b) (dual D) := by
  intro v hv
  have hm : v.dual ∈ D := by simpa using dual_mem.mpr hv
  have := h _ hm
  rw [Row.dual_γ] at this
  omega

namespace Chain

theorem angular (h : Chain D t S r) (hb : AtMost b D) : AtMost (b+1) S := by
  induction h with
  | nil => simp [AtMost]
  | take _ _ ih =>
    have hp := atMost_cons.mp hb
    rw [slot_γ] at hp
    exact atMost_cons.mpr ⟨by rw [slot_γ]; omega,ih hp.2⟩
  | pass _ _ _ ih =>
    have hp := atMost_cons.mp hb
    exact atMost_cons.mpr ⟨by omega,ih hp.2⟩

theorem angular_no (h : Chain D t S r) (hb : AtMost b D)
    (hn : slot b t ∉ D) : AtMost b S := by
  induction h with
  | nil => simp [AtMost]
  | @take D S t c r hc hh _ =>
    have hp := (atMost_cons.mp hb).1
    rw [slot_γ] at hp
    have he : c ≠ b := fun h ↦ hn (by rw [← h]; exact mem_cons_self _ _)
    have hr := hh.angular hc
    refine atMost_cons.mpr ⟨by rw [slot_γ]; omega,?_⟩
    intro v hv
    exact le_trans (hr v hv) (by omega)
  | pass _ _ _ ih =>
    have hp := atMost_cons.mp hb
    exact atMost_cons.mpr ⟨hp.1,ih hp.2 (fun h ↦ hn (mem_cons_of_mem h))⟩

/-- The reverse shift, starting at the successor of the last selected
label in the original coordinates, undoes the entire forward shift. -/
theorem inverse (h : Chain D t S r) : Chain (dual S) (-stopLabel D t r) (dual D) r := by
  induction h with
  | nil => exact Chain.nil _
  | @take D S t b r hb hh ih =>
    rw [stop_take,dual_cons,dual_cons,dual_slot_eq,dual_slot_eq]
    have e₁ : -b = -(b+1)+1 := by omega
    have e₂ : -t = -(t+1)+1 := by omega
    rw [e₁,e₂]
    apply ih.last_take (hh.angular hb).reflect_bound (e₁ ▸ hb.reflect_bound)
    have he := hh.bounds.2
    simp only [stopLabel,dual_card]
    omega
  | @pass D S v t r hb hv hh ih =>
    rw [stop_pass,dual_cons,dual_cons]
    apply ih.last_pass
    · rw [Row.dual_γ]
      exact (hh.angular_no hb (fun h ↦ hv (mem_cons_of_mem h))).reflect_bound
    have e : stopLabel (dual S) (-stopLabel D t r) r = -t := by
      have he := hh.bounds.2
      simp only [stopLabel,dual_card]
      omega
    rw [e,Row.dual_γ,← dual_slot_eq]
    intro he
    exact hv (mem_cons.mpr (.inl (by simpa using congrArg Row.dual he)))

end Chain
end Upq.Angular
