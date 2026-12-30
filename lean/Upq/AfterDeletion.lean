import Upq.Adjoining

/-! # The two signs after deletion in Section 18 -/

namespace Upq.Angular.SignPredicates
open Multiset

variable {S : SignPredicates} {m g : ℕ} {D R : Rows} {y : Row} {a b : ℤ}

theorem Obstruction.last_lt (h : S.Obstruction m D y a b) : y.γ < b := by
  obtain ⟨x,hx,hb,_⟩ := h.radius
  exact (h.last.dual_lt hx).trans_eq hb

theorem Obstruction.longer (h : S.Obstruction m D y a b) (sel : Selection D a b g R) :
    Selection (y ::ₘ D) a b g (y ::ₘ R) := by
  refine ⟨by rw [sel.decomp,add_cons],sel.length,?_⟩
  intro x hx he
  rcases mem_cons.mp hx with rfl|hx
  · exact False.elim (h.last_lt.ne he)
  · exact sel.stop x hx he

theorem after_deletion (faces : S.Faces) (auxface : S.AuxiliaryFace)
    (poles : S.Poles) (bound : S.UpperBound) (remove : S.RemovePortion)
    (restore : S.RestoreTests) (ins : S.Insert) (first : S.FirstInsert)
    (dualP : S.DualPositive) (del : S.DeleteExtreme)
    (small : S.Smaller m) (h : S.Obstruction m D y a b) (sel : Selection D a b g R) :
    S.Remaining R (a+g) y.u := by
  have hb := atMost_cons.mpr ⟨h.last_lt.le,h.first⟩
  have long := h.longer sel
  have hr := (atMost_add.mp (long.decomp ▸ hb)).2
  have he : S.E (y ::ₘ R) (a+g) := remove hr (long.decomp ▸ h.tests) (long.decomp ▸ h.auxiliary)
  have ht := tests_after_removal faces poles bound restore hb h.tests h.auxiliary h.gap long he
  have hsize : R.card + 2 ≤ m := by rw [h.size,sel.decomp,card_add]; omega
  have hp := small _ (by rw [card_cons]; omega) ht
  have hy : Strict y.dual (dual R) := h.last.mono (by
    rw [sel.decomp,dual_add]
    exact le_add_self)
  obtain ⟨hpos,hq⟩ := lower_extreme dualP del ins hy.extreme hp
  have hc : Cut R {y} := by
    intro x hx z hz
    rw [mem_singleton.mp hz]
    exact hy.dual_lt hx
  have hl := auxface hc (a := a+g) (by rw [add_comm,singleton_add]; exact he)
  exact ⟨hpos,small.full ins first hsize hpos hl,hq⟩

end Upq.Angular.SignPredicates
