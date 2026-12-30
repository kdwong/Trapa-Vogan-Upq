import Upq.DetComparison
import Upq.MixedConclusion
import Upq.MixedStep

/-! # Direct comparison for the mixed form in the final configuration

The least-length proof only uses the mixed form in degree one. We work in
the compact picture of the dual list, with its defining position first.
The last argument of the predicate below is immaterial in this proof. -/

namespace Upq.Angular.Opposition
open Multiset

def mixedOne (D : Rows) (a w : ℤ) : Prop :=
  ∀ {m : ℕ} (A : Order m), A.Presents (dual D) →
    ∀ M : Space m, M.Rational → A.mixedSign M ((1-w:ℤ):ℝ) a

def oneSigns := signs (fun D a w _ ↦ mixedOne D a w)

/-- In the range used in Section 18 the dual sign on the remaining
list gives the mixed sign directly. No partial trace is required. -/
theorem direct_mixed {D R : Rows} {g : ℕ} {a b w : ℤ}
    (hd : D = portion b a g + R) (hw : w < a+g) (ho : a+w-1 ≤ b)
    (hp : polynomial D a) (hr : positive R) (hq : polynomial (dual R) (1-w)) :
    mixedOne D a w := by
  intro m A ha M hm
  obtain ⟨B,hb⟩ := presentation (dual R)
  have he : A.Presents (dual (portion (b-1+1) (a-1+1) g + R)) := by
    rw [sub_add_cancel,sub_add_cancel,← hd]
    exact ha
  obtain ⟨Y⟩ := Order.det_order he hb
  have hf := hq B hb _ (hm.contragredient.subrank Y.S.inj_old)
  have ht : polynomial (dual (dual D)) (a-1+1) := by
    rw [dual_dual,sub_add_cancel]
    exact hp
  have hα : 0 ≤ (((1-w:ℤ):ℝ) - (((a-1:ℤ):ℝ) - ((b-1:ℤ):ℝ))) := by
    exact_mod_cast (by omega : 0 ≤ (1-w) - ((a-1) - (b-1)))
  have hβ : 0 < ((1-w:ℤ):ℝ) + ((a-1:ℤ):ℝ) + g := by
    exact_mod_cast (by omega : 0 < (1-w) + (a-1) + g)
  have H := Y.mixed_sign ha hb hm ((dual_positive R).mpr hr) hf ht hα hβ
  rwa [← Int.cast_one (R := ℝ),← Int.cast_add,sub_add_cancel] at H

theorem direct_contradiction {m g : ℕ} {D R : Rows} {y : Row} {a b : ℤ}
    (h : oneSigns.Obstruction m D y a b) (sel : Selection D a b g R)
    (hr : oneSigns.Remaining R (a+g) y.u) : False :=
  h.failure (direct_mixed sel.decomp (h.bounds sel).2.1 h.orientation h.left hr.positive hr.right)

end Upq.Angular.Opposition
