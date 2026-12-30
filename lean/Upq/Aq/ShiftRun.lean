import Upq.Aq.Longest

/-! # The chosen occurrences listed in reverse order -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


inductive ShiftRun : Rows → Rows → ℤ → ℤ → Prop
  | nil (t : ℤ) : ShiftRun 0 0 t (t-1)
  | last {U V : Rows} {t x b : ℤ} (hb : AtLeast b U) (tail : ShiftRun U V t (x-1)) :
      ShiftRun (slot b x ::ₘ U) (slot (b+1) (x+1) ::ₘ V) t x

namespace ShiftRun

theorem angular (h : ShiftRun D R t x) (hb : AtLeast b D) : AtLeast (b+1) R := by
  induction h with
  | nil => simp [AtLeast]
  | last _ _ ih =>
    have hp := atLeast_cons.mp hb
    rw [slot_γ] at hp
    exact atLeast_cons.mpr ⟨by rw [slot_γ]; omega,ih hp.2⟩

theorem runs (h : ShiftRun D R t x) : Run D t x ∧ Run R (t+1) (x+1) := by
  induction h with
  | nil a => exact ⟨Run.nil _,by simpa using Run.nil (a+1)⟩
  | last hb hh ih =>
    have h₁ := ih.1.append hb
    have h₂ := ih.2.append (hh.angular hb)
    rw [sub_add_cancel] at h₁ h₂
    exact ⟨h₁,h₂⟩

theorem prepend (h : ShiftRun D R (t+1) x) (hb : AtMost b D) :
    ShiftRun (slot b t ::ₘ D) (slot (b+1) (t+1) ::ₘ R) t x := by
  generalize he : t+1 = s at h
  induction h with
  | nil =>
    rw [← he]
    rw [add_sub_cancel_right]
    exact ShiftRun.last (by simp [AtLeast]) (ShiftRun.nil _)
  | last hg hh ih =>
    have hp := atMost_cons.mp hb
    rw [slot_γ] at hp
    rw [cons_swap,cons_swap (slot (b+1) _)]
    exact ShiftRun.last (atLeast_cons.mpr ⟨by rw [slot_γ]; exact hp.1,hg⟩) (ih hp.2 he)

end ShiftRun

theorem Chain.movement (h : Chain D t S r) :
    ∃ U V R, D = U + R ∧ S = V + R ∧ ShiftRun U V t (stopLabel D t r - 1) := by
  induction h with
  | nil t => exact ⟨0,0,0,by simp,by simp,by simpa [stopLabel] using ShiftRun.nil t⟩
  | take hb _ ih =>
    obtain ⟨U,V,R,rfl,rfl,hu⟩ := ih
    rw [stop_take]
    exact ⟨_,_,R,(cons_add _ _ _).symm,(cons_add _ _ _).symm,
      hu.prepend (atMost_add.mp hb).1⟩
  | @pass D S u t r hb hn hh ih =>
    obtain ⟨U,V,R,rfl,rfl,hu⟩ := ih
    rw [stop_pass]
    exact ⟨U,V,u ::ₘ R,by rw [add_cons],by rw [add_cons],hu⟩

end Upq.Angular
