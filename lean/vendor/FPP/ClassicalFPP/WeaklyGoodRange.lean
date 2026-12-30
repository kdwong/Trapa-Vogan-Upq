import SharedGK.Modules.Basic
import Mathlib.Data.Real.Basic

/-! # The weakly good inequalities

For a fixed parabolic and inducing datum, index the shifted real coroot
pairings by the roots of the nilradical.

Blueprint: classical_fpp.weak_range_core
-/

namespace ClassicalFPP

/-- The shifted real coroot pairing is nonnegative at every nilradical root. -/
def InWeaklyGoodRange {ι : Type*} (pairing : ι → ℝ) : Prop :=
  ∀ β, 0 ≤ pairing β

theorem inWeaklyGoodRange_of_goodRange {ι : Type*} {pairing : ι → ℝ}
    (h : ∀ β, 0 < pairing β) : InWeaklyGoodRange pairing :=
  fun β => (h β).le

/-- In the application, each index is a proper inducing datum together with
an isomorphism of its induced module to the specified module. -/
theorem not_exists_goodRange_of_not_exists_weaklyGoodRange
    {D : Type*} {ι : D → Type*} {pairing : (d : D) → ι d → ℝ}
    (h : ¬ ∃ d, InWeaklyGoodRange (pairing d)) :
    ¬ ∃ d, ∀ β, 0 < pairing d β :=
  fun ⟨d, hd⟩ => h ⟨d, inWeaklyGoodRange_of_goodRange hd⟩

end ClassicalFPP
