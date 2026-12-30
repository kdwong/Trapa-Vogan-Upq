import Upq.SingleShift

/-! # Appending a last step in angular order -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


def AtLeast (b : ℤ) (D : Rows) := ∀ v ∈ D, b ≤ v.γ

theorem atLeast_cons : AtLeast b (u ::ₘ D) ↔ b ≤ u.γ ∧ AtLeast b D := by
  simp [AtLeast]

/-- The next requested label after a chain leaving r rows unchanged. -/
def stopLabel (D : Rows) (t : ℤ) (r : ℕ) := t + D.card - r

theorem stop_take : stopLabel (u ::ₘ D) t r = stopLabel D (t+1) r := by
  simp only [stopLabel,card_cons]
  omega

@[simp] theorem stop_pass : stopLabel (u ::ₘ D) t (r+1) = stopLabel D t r := by
  simp only [stopLabel,card_cons]
  omega

namespace Chain

theorem stuck (h : Chain D t S r) (hu : Uniform b D) (hn : slot b t ∉ D) :
    stopLabel D t r = t := by
  induction h with
  | nil => simp [stopLabel]
  | @take D _ t c r _ _ _ =>
    have he : c = b := by simpa using hu _ (mem_cons_self _ _)
    subst c
    exact (hn (mem_cons_self _ _)).elim
  | pass _ _ _ ih =>
    rw [stop_pass]
    exact ih (fun _ hy ↦ hu _ (mem_cons_of_mem hy)) (fun hy ↦ hn (mem_cons_of_mem hy))

theorem last_pass (h : Chain D t S r) (ha : AtLeast u.γ D)
    (hn : slot u.γ (stopLabel D t r) ≠ u) :
    Chain (u ::ₘ D) t (u ::ₘ S) (r+1) := by
  induction h with
  | nil =>
    simp [stopLabel] at hn
    exact Chain.pass (by simp [AtMost]) (by simpa using hn) (Chain.nil _)
  | @take D S t b r hb _ ih =>
    have hp := atLeast_cons.mp ha
    rw [slot_γ] at hp
    rw [stop_take] at hn
    rw [cons_swap,cons_swap u]
    exact Chain.take (atMost_cons.mpr ⟨hp.1,hb⟩) (ih hp.2 hn)
  | @pass D S v t r hb hv hh ih =>
    have hp := atLeast_cons.mp ha
    rw [stop_pass] at hn
    rw [cons_swap,cons_swap u]
    apply Chain.pass (atMost_cons.mpr ⟨hp.1,hb⟩) _ (ih hp.2 hn)
    rw [cons_swap]
    rw [mem_cons,not_or]
    refine ⟨?_,hv⟩
    intro he
    have eq : v.γ = u.γ := by simpa using congrArg Row.γ he
    have hu : Uniform v.γ D := fun w hw ↦ le_antisymm (hb w hw) (eq ▸ hp.2 w hw)
    rw [hh.stuck hu (fun hm ↦ hv (mem_cons_of_mem hm)),← eq] at hn
    exact hn he

theorem last_take (h : Chain D t S r) (ha : AtLeast b D) (hs : AtLeast (b+1) S)
    (he : x = stopLabel D t r) :
    Chain (slot b x ::ₘ D) t (slot (b+1) (x+1) ::ₘ S) r := by
  induction h with
  | nil =>
    simp [stopLabel] at he
    subst x
    exact Chain.take (by simp [AtMost]) (Chain.nil _)
  | take hb _ ih =>
    rw [stop_take] at he
    rw [cons_swap,cons_swap (slot (b+1) _)]
    have hp := atLeast_cons.mp ha
    simp only [slot_γ] at hp
    exact Chain.take (atMost_cons.mpr ⟨by simpa using hp.1,hb⟩)
      (ih hp.2 (atLeast_cons.mp hs).2 he)
  | @pass D S v t r hb hv hh ih =>
    have hp := atLeast_cons.mp hs
    rw [stop_pass] at he
    rw [cons_swap,cons_swap (slot (b+1) _)]
    apply Chain.pass (atMost_cons.mpr ⟨by rw [slot_γ]; omega,hb⟩) _
      (ih (atLeast_cons.mp ha).2 hp.2 he)
    rw [cons_swap,mem_cons,not_or]
    refine ⟨fun e ↦ ?_,hv⟩
    have eq := congrArg Row.γ e
    rw [slot_γ,slot_γ] at eq
    omega

end Chain
end Upq.Angular
