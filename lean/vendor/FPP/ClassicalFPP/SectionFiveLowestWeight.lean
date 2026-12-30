import ClassicalFPP.SectionFiveContents
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The norm comparison in Proposition 5.2, from the diagonal weight bounds. -/

noncomputable section
open scoped Classical BigOperators

namespace ClassicalFPP.SectionFive

/-- A discrete supporting line for the minimum in Proposition 5.2.
This form avoids introducing the auxiliary function `H_m`. -/
theorem discrete_norm_support {m k u v : ℕ} (hk : k ≤ 2 * m + 1) :
    (k : ℤ) ^ 2 + (2 * k - 1 : ℤ) * ((u : ℤ) + v - k) ≤
      (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + 4 * m * u := by
  have hu : (u : ℤ) * ((u : ℤ) - 1) ≥ 0 := by
    by_cases h : u = 0
    · simp [h]
    · exact mul_nonneg (by omega) (by omega)
  have hv : ((v : ℤ) - k) * ((v : ℤ) - k + 1) ≥ 0 := by
    rcases le_or_gt (k : ℤ) v with h | h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hk' : (k : ℤ) ≤ 2 * m + 1 := by exact_mod_cast hk
  have h := mul_nonneg (show 0 ≤ (u : ℤ) by omega) (show 0 ≤ (4 * m - 2 * k + 2 : ℤ) by omega)
  nlinarith

/-- For the retained compact weights, the minimum defining `H_m(k)`
is attained at `u=0` and equals `k²`. -/
theorem discrete_minimum {m k : ℕ} (hk : k ≤ 2 * m + 1) :
    IsLeast {z : ℤ | ∃ u : ℕ, u ≤ k ∧ z = (u : ℤ) ^ 2 + ((k - u : ℕ) : ℤ) ^ 2 + 4 * m * u}
      ((k : ℤ) ^ 2) := by
  refine ⟨⟨0, Nat.zero_le _, by simp⟩, ?_⟩
  rintro z ⟨u, hu, rfl⟩
  have h := discrete_norm_support (u := u) (v := k - u) hk
  simpa only [Nat.cast_sub hu, add_sub_cancel, sub_self, mul_zero, add_zero] using h


/-- The sum of the first `j` coordinates; `j=0` gives the empty sum. -/
def prefixSum {n : ℕ} (d : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i, if i.val < j then d i else 0

private theorem prefixSum_castSucc {n j : ℕ} (d : Fin (n + 1) → ℤ) (hj : j ≤ n) :
    prefixSum (fun i : Fin n ↦ d i.castSucc) j = prefixSum d j := by
  unfold prefixSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, if_neg (show ¬ n < j by omega), add_zero, Fin.val_castSucc]

/-- Abel's finite-sum inequality for nonnegative decreasing coefficients. -/
theorem weighted_sum_nonneg {n : ℕ} (w d : Fin n → ℤ) (hw : Antitone w)
    (hw₀ : ∀ i, 0 ≤ w i) (hd : ∀ j, j ≤ n → 0 ≤ prefixSum d j) :
    0 ≤ ∑ i, w i * d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let c := w (Fin.last n)
    have hs := ih (fun i ↦ w i.castSucc - c) (fun i ↦ d i.castSucc)
      (fun i j hij ↦ sub_le_sub_right (hw (Fin.castSucc_le_castSucc_iff.mpr hij)) c)
      (fun i ↦ sub_nonneg.mpr (hw (Fin.le_last _)))
      (fun j hj ↦ by rw [prefixSum_castSucc d hj]; exact hd j (by omega))
    have hall : 0 ≤ ∑ i, d i := by
      have h := hd (n + 1) le_rfl
      simpa only [prefixSum, Fin.is_lt, if_true] using h
    have he : (∑ i, w i * d i) =
        (∑ i : Fin n, (w i.castSucc - c) * d i.castSucc) + c * ∑ i, d i := by
      rw [Fin.sum_univ_castSucc (fun i ↦ w i * d i), Fin.sum_univ_castSucc d]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [c]
      ring
    rw [he]
    exact add_nonneg hs (mul_nonneg (hw₀ _) hall)

/-- Given the diagonal-torus prefix inequalities, the residual weight
`(0|lam)` minimizes the shifted compact norm. The nonnegative omitted tail
terms may be added to the left-hand side. -/
theorem residual_norm_minimum {s m : ℕ} (ξ η lam : Fin s → ℕ) (hlam : Antitone lam)
    (hbound : ∀ i, lam i ≤ 2 * m + 1)
    (hprefix : ∀ j, j ≤ s →
      prefixSum (fun i ↦ (lam i : ℤ)) j ≤ prefixSum (fun i ↦ (ξ i : ℤ) + η i) j) :
    (∑ i : Fin s, ((lam i : ℤ) ^ 2 + 4 * ((s : ℤ) - i.val) * lam i)) ≤
      ∑ i : Fin s, ((ξ i : ℤ) ^ 2 + (η i : ℤ) ^ 2 +
        4 * ((m : ℤ) + s - i.val) * ξ i + 4 * ((s : ℤ) - i.val) * η i) := by
  let d := fun i : Fin s ↦ (ξ i : ℤ) + η i - lam i
  let w := fun i : Fin s ↦ (2 * lam i - 1 : ℤ) + 4 * ((s : ℤ) - (i : ℕ))
  have hw : Antitone w := by
    intro i j hij
    have h := hlam hij
    have hv : (i : ℕ) ≤ j.val := hij
    dsimp [w]
    omega
  have hw₀ (i : Fin s) : 0 ≤ w i := by
    have := i.isLt
    dsimp [w]
    omega
  have hd (j : ℕ) (hj : j ≤ s) : 0 ≤ prefixSum d j := by
    have h := hprefix j hj
    have he : prefixSum d j = prefixSum (fun i ↦ (ξ i : ℤ) + η i) j -
        prefixSum (fun i ↦ (lam i : ℤ)) j := by
      simp only [prefixSum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp [d]
    rw [he]
    exact sub_nonneg.mpr h
  have hs := weighted_sum_nonneg w d hw hw₀ hd
  have hsum :
      (∑ i : Fin s, (((lam i : ℤ) ^ 2 + 4 * ((s : ℤ) - i.val) * lam i) + w i * d i)) ≤
        ∑ i : Fin s, ((ξ i : ℤ) ^ 2 + (η i : ℤ) ^ 2 +
          4 * ((m : ℤ) + s - i.val) * ξ i + 4 * ((s : ℤ) - i.val) * η i) := by
    apply Finset.sum_le_sum
    intro i _
    convert add_le_add_right (discrete_norm_support (u := ξ i) (v := η i) (hbound i))
      (4 * ((s : ℤ) - i.val) * ((ξ i : ℤ) + η i)) using 1 <;> first | rfl | ring
  rw [Finset.sum_add_distrib] at hsum
  linarith

end ClassicalFPP.SectionFive
