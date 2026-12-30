import Upq.Aq.ShiftRun

/-! # A common angular block in the two chains -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


theorem separated_le (hp : S ≤ D + R) (h : ∀ u ∈ D, u ∉ S) : S ≤ R := by
  induction D using Multiset.induction_on with
  | empty => simpa using hp
  | cons u D ih =>
    rw [cons_add] at hp
    exact ih (le_delete_row hp (h _ (mem_cons_self _ _))) (fun _ hu ↦ h _ (mem_cons_of_mem hu))

theorem separated_lower (hp : S ≤ D + R) (hd : AtLeast b D) (hs : AtMost c S) (hc : c < b) :
    S ≤ R := by
  apply separated_le hp
  exact fun _ hu hv ↦ hc.not_ge ((hd _ hu).trans (hs _ hv))

/-- Read one run backwards and the other forwards. In the block of
weight x + y the two end occurrences coincide. They cancel once, even
when the two labels are equal or further copies remain. -/
theorem ShiftRun.meet (h : ShiftRun D W t x) (hr : Run S y z)
    (hs : S ≤ D + R) (hb : x+y = b) (hd : AtLeast b D) (hc : AtMost b S) :
    ∃ V ≤ W + R, Run V y z ∧ AtMost (b+1) V := by
  induction h generalizing y S with
  | nil =>
    exact ⟨S,hs,hr,fun _ hu ↦ le_trans (hc _ hu) (by omega)⟩
  | @last U V t x d ha hh ih =>
    have h₁ := (atLeast_cons.mp hd).1
    rw [slot_γ] at h₁
    have h₂ := atLeast_cons.mpr ⟨(slot_γ d x).ge,ha⟩
    by_cases h₃ : b = d
    · subst d
      cases hr with
      | nil => exact ⟨0,by simp,Run.nil _,by simp [AtMost]⟩
      | @step T c y z he ht =>
        have h₄ := (atMost_cons.mp hc).1
        rw [slot_γ] at h₄
        by_cases h₅ : c = b
        · subst c
          have eq : slot b x = slot b y := by rw [← slot_comm b x,show b-x = y by omega]
          rw [cons_add,eq,cons_le_cons_iff] at hs
          obtain ⟨P,hp,hP,hp'⟩ := ih ht hs (by omega) ha he
          rw [cons_add,← slot_comm (b+1) (x+1),show b+1-(x+1) = y by omega]
          exact ⟨_,cons_le_cons _ hp,Run.step hp' hP,atMost_cons.mpr ⟨by simp,hp'⟩⟩
        · have h₆ := atMost_cons.mpr ⟨(slot_γ c y).le,he⟩
          exact ⟨_,le_trans (separated_lower hs h₂ h₆ (by omega)) (le_add_self),
            Run.step he ht,fun _ hu ↦ le_trans (hc _ hu) (by omega)⟩
    · exact ⟨S,le_trans (separated_lower hs h₂ hc (by omega)) (le_add_self),hr,
        fun _ hu ↦ le_trans (hc _ hu) (by omega)⟩

end Upq.Angular
