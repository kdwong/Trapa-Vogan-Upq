import Upq.Aq.Meeting

/-! # Exact forward and reverse intervals, without the sign conditions -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


def Across (D : Rows) (t x : ℤ) : Prop := ∀ v ∈ D, v.v < t → v.u ≤ x

def Step (D : Rows) (t x : ℤ) (S : Rows) : Prop :=
  ∃ r, Chain D t S r ∧ stopLabel D t r = x+1

def Extent (D : Rows) (t x : ℤ) : Prop := Reach D t x ∧ ¬Reach D t (x+1)

def ReverseExtent (D : Rows) (y z : ℤ) : Prop := Extent (dual D) (-z) (-y)

theorem Run.truncate (h : Run R t x) (ha : t ≤ a+1) (hb : a ≤ x) :
    ∃ W ≤ R, Run W t a := by
  induction h with
  | nil t =>
    rw [show a = t-1 by omega]
    exact ⟨0,le_rfl,Run.nil _⟩
  | @step D b t x hc ht ih =>
    by_cases he : t = a+1
    · rw [show a = t-1 by omega]
      exact ⟨0,by simp,Run.nil _⟩
    obtain ⟨W,hw,hW⟩ := ih (by omega) hb
    exact ⟨_,cons_le_cons _ hw,Run.step (hc.mono hw) hW⟩

theorem Reach.truncate (h : Reach D t x) (ha : t ≤ a+1) (hb : a ≤ x) :
    Reach D t a := by
  obtain ⟨R,hr,hR⟩ := h
  obtain ⟨W,hw,hW⟩ := hR.truncate ha hb
  exact ⟨_,hw.trans hr,hW⟩

theorem Reach.bound (h : Reach D t x) : t ≤ x+1 ∧ x+1 ≤ t + D.card := by
  obtain ⟨R,hr,hR⟩ := h
  have := hR.bound
  have := card_le_card hr
  omega

theorem Extent.maximal (h : Extent D t x) (ha : Reach D t a) : a ≤ x := by
  by_contra! e
  have := h.1.bound
  exact h.2 (ha.truncate (by omega) (by omega))

theorem Step.exact (h : Step D t x S) : Extent D t x := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨by simpa [he] using hr.reaches,fun hm ↦ ?_⟩
  exact (hr.maximal hm).ne he.symm

theorem Extent.move (h : Extent D t x) : ∃ S, Step D t x S := by
  obtain ⟨S,r,hr⟩ := chain_exists D t
  have := h.maximal hr.reaches
  have := hr.maximal h.1
  exact ⟨S,r,hr,by omega⟩

theorem Step.inverse (h : Step D t x S) : Step (dual S) (-(x+1)) (-(t+1)) (dual D) := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r,he ▸ hr.inverse,?_⟩
  have := hr.bounds
  unfold stopLabel at *
  rw [dual_card]
  omega

theorem Step.movement (h : Step D t x S) :
    ∃ U V R, D = U + R ∧ S = V + R ∧ ShiftRun U V t x := by
  obtain ⟨r,hr,he⟩ := h
  simpa only [he,add_sub_cancel_right] using hr.movement

theorem Step.again (h : Step D t x S) : Reach S (t+1) (x+1) := by
  obtain ⟨r,hr,he⟩ := h
  exact he ▸ hr.again

theorem ReverseExtent.reach (h : ReverseExtent D y z) : Reach D y z := by
  simpa using h.1.inverse

theorem ReverseExtent.earliest (h : ReverseExtent D y z) (he : Reach D a z) : y ≤ a :=
  neg_le_neg_iff.mp (Extent.maximal h he.inverse)

theorem reverse_of_reach (h : Reach D y z) (hn : ¬Reach D (y-1) z) :
    ReverseExtent D y z := by
  refine ⟨h.inverse,fun e ↦ hn ?_⟩
  rw [show y - 1 = -(-y+1) by omega]
  simpa using e.inverse

end Upq.Angular
