import Upq.Aq.ReverseChain

/-! # Consecutive labels in distinct occurrences

A run records just the selected rows. Its last parameter is the
inclusive last label, with t − 1 for the empty run. -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


inductive Run : Rows → ℤ → ℤ → Prop
  | nil (t : ℤ) : Run 0 t (t-1)
  | step {D : Rows} {b t x : ℤ} (hb : AtMost b D) (tail : Run D (t+1) x) :
      Run (slot b t ::ₘ D) t x

def Reach (D : Rows) (t x : ℤ) := ∃ U ≤ D, Run U t x

theorem le_delete_row (h : R ≤ u ::ₘ D) (hu : u ∉ R) : R ≤ D := by
  obtain ⟨W,he⟩ := Multiset.le_iff_exists_add.mp h
  have hw : u ∈ R + W := he ▸ mem_cons_self _ _
  obtain ⟨V,rfl⟩ := exists_cons_of_mem ((mem_add.mp hw).resolve_left hu)
  rw [add_cons,cons_inj_right] at he
  exact Multiset.le_iff_exists_add.mpr ⟨V,he⟩

namespace Run

theorem bound (h : Run D t x) : t + D.card = x+1 := by
  induction h with
  | nil => simp
  | step _ _ ih => rw [card_cons]; omega

theorem append (h : Run D t x) (hb : AtLeast b D) :
    Run (slot b (x+1) ::ₘ D) t (x+1) := by
  induction h with
  | nil t =>
    rw [sub_add_cancel]
    exact Run.step (by simp [AtMost]) (by simpa using Run.nil (t+1))
  | step he _ ih =>
    have ha := atLeast_cons.mp hb
    rw [slot_γ] at ha
    rw [cons_swap]
    exact Run.step (atMost_cons.mpr ⟨by rw [slot_γ]; exact ha.1,he⟩) (ih ha.2)

theorem inverse (h : Run D t x) : Run (dual D) (-x) (-t) := by
  induction h with
  | nil t =>
    rw [show -t = -(t-1)-1 from by omega]
    exact Run.nil _
  | @step D b t x hb _ ih =>
    rw [dual_cons,dual_slot_eq,show -t = -(t+1)+1 from by omega]
    exact ih.append hb.reflect_bound

theorem lower (h : Run D t x) : ∀ v ∈ D, t ≤ v.u ∧ v.v ≤ x := by
  induction h with
  | nil => simp
  | @step D b t x hb ht ih =>
    intro v hv
    rcases mem_cons.mp hv with rfl|hv
    · have := ht.bound
      have := slot_bounds b t
      omega
    have := ih _ hv
    omega

theorem removed (h : Run R t x) (hle : R ≤ u ::ₘ D)
    (hb : AtMost u.γ D) (hn : slot u.γ t ∉ u ::ₘ D) : R ≤ D := by
  cases h with
  | nil => simp
  | @step W b t x hw hh =>
    have hm := mem_of_le hle (mem_cons_self _ _)
    have hc : b ≤ u.γ := by simpa using atMost_cons.mpr ⟨le_rfl,hb⟩ _ hm
    have hs : b ≠ u.γ := fun e ↦ hn (e ▸ hm)
    apply le_delete_row hle
    intro e
    have h : u.γ ≤ b := atMost_cons.mpr ⟨by simp,hw⟩ _ e
    omega

end Run

theorem Reach.inverse (h : Reach D t x) : Reach (dual D) (-x) (-t) := by
  obtain ⟨R,hr,he⟩ := h
  exact ⟨dual R,Multiset.map_le_map hr,he.inverse⟩

end Upq.Angular
