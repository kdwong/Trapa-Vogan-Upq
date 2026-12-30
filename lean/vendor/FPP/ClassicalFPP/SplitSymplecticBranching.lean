import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace ClassicalFPP

/-- In the unraised source, all first-entry shifts and all nonnegative plane
defects vanish if their total trace contribution is zero. -/
theorem splitSymplectic_fiber_unraised_of_trace {I : Type*} [Fintype I]
    (a : I → ℤ) (d : I → ℕ) (ha : ∀ i, a i ≤ 0)
    (htrace : (∑ i, (a i - (d i : ℤ))) = 0) :
    ∀ i, a i = 0 ∧ d i = 0 := by
  have hle (i : I) : a i - (d i : ℤ) ≤ 0 := by
    have := ha i
    omega
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦ hle i)).mp htrace
  intro i
  have := hz i (Finset.mem_univ i)
  have := ha i
  omega

/-- A single available upper entry and a trace increase of two force precisely
one first-entry shift of one and no plane defects. -/
theorem splitSymplectic_fiber_one_raise_of_trace {I : Type*} [Fintype I]
    (a : I → ℤ) (d : I → ℕ)
    (ha : ∀ i, a i ≤ 1) (hone : ∀ i j, 0 < a i → 0 < a j → i = j)
    (htrace : (∑ i, (a i - (d i : ℤ))) = 1) :
    ∃ j, a j = 1 ∧ (∀ i, d i = 0) ∧ (∀ i, i ≠ j → a i = 0) := by
  classical
  have hp : ∃ i, 0 < a i - (d i : ℤ) := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ h i)
    rw [htrace] at hh
    omega
  obtain ⟨j, hj⟩ := hp
  have hjp : 0 < a j := by omega
  have hj' : a j = 1 ∧ d j = 0 := by
    have := ha j
    omega
  have hle (i : I) (hi : i ≠ j) : a i ≤ 0 :=
    le_of_not_gt (fun hp ↦ hi (hone i j hp hjp))
  have hsum : (∑ i ∈ Finset.univ.erase j, (a i - (d i : ℤ))) = 0 := by
    have he := Finset.sum_erase_add Finset.univ (fun i ↦ a i - (d i : ℤ)) (Finset.mem_univ j)
    simpa [htrace, hj'.1, hj'.2] using he
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i hi ↦
    sub_nonpos.mpr ((hle i (Finset.mem_erase.mp hi).1).trans (Int.natCast_nonneg _)))).mp hsum
  have hother (i : I) (hi : i ≠ j) : a i = 0 ∧ d i = 0 := by
    have := hz i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have := hle i hi
    omega
  exact ⟨j, hj'.1, fun i ↦ if he : i = j then he ▸ hj'.2 else (hother i he).2,
    fun i hi ↦ (hother i hi).1⟩


/-- The trace and top-entry bound give the line-exchange degrees in the
equal-parity and opposite-parity cases, respectively. -/
theorem splitSymplectic_local_line_degrees {A e a b : ℤ}
    (hab : b ≤ a) (ha : a ≤ A + e) :
    (a + b = 2 * A - 2 + 2 * e → a - b = 0 ∨ a - b = 2) ∧
    (a + b = 2 * A - 1 + 2 * e → a - b = 1) := by
  constructor <;> omega

/-- The top two entries and the trace bound the spread in a plane
and line exchange. -/
theorem splitSymplectic_local_plane_line_spread {A e k a b c : ℤ}
    (ha : a ≤ A + e) (hab : a + b ≤ 2 * A + e)
    (htrace : a + b + c = 3 * A - k - 1 + 2 * e) : a - c ≤ k + 1 := by
  omega

/-- End interlacing leaves only the unraised and raised types. -/
theorem splitSymplectic_local_end_interlacing {e r s : ℕ} (he : e ≤ 1) (hr : r ≤ e)
    (htrace : (r : ℤ) - s = -1 + 2 * (e : ℤ)) :
    (e = 0 ∧ r = 0 ∧ s = 1) ∨ (e = 1 ∧ r = 1 ∧ s = 0) := by
  omega
end ClassicalFPP
