import Upq.ExtremeDrop
import Upq.MixedConclusion
import Upq.MoveEnds
import Upq.DualSigns

/-! # Lemma 9.1 by iteration of the one-row change -/

namespace Upq.Angular
open Multiset
variable {D : Rows} {x y : Row} {a b : ℤ}
namespace Opposition
variable {mixed : Rows → ℤ → ℤ → ℕ → Prop}

theorem extreme_iff (he : Extreme x D) (hv : y.v = x.v) (hu : x.u ≤ y.u) :
    positive (x ::ₘ D) ↔ positive (y ::ₘ D) := by
  obtain ⟨d,hd⟩ := Int.le.dest hu
  clear hu
  induction d generalizing x with
  | zero =>
    have h : x = y := Row.ext (by omega) hv.symm
    rw [h]
  | succ d ih =>
    have h : Extreme x.nextUpper D := by
      constructor
      · exact fun z hz ↦ (he.1 z hz).trans (Int.le_add_one le_rfl)
      · intro z hz h
        change z.u = x.u+1 at h
        have := he.1 z hz
        omega
    exact (step_both he).trans (ih h hv (by change x.u+1+↑d = _; omega))

theorem move : (signs mixed).Move :=
  fun he h ↦ (extreme_iff he h.fixed h.bigger.le).mpr

end Opposition
end Upq.Angular
