import Upq.CompactModule
import Mathlib.Data.Fin.Tuple.Sort

/-! # The unmatched positions in Section 5.1

Write all contents doubled. If b is such a content, the upper and lower
entries in (5) are (b − s)/2 and (b + s)/2, where s is the number of
unmatched upper entries below b minus the number above it. -/

namespace Upq.Angular
variable {n d : ℕ}

/-- Twice the half-sum of positive roots for the remaining compact factor. -/
def staircase (d : ℕ) : Weight d := fun i ↦ (d : ℤ) - 1 - 2 * i.val

def imbalance (δ : Weight d) (b : ℤ) : ℤ :=
  ∑ j, if δ j < b then 1 else if b < δ j then -1 else 0

theorem staircase_strict (d : ℕ) : StrictAnti (staircase d) := by
  intro i j hij
  unfold staircase
  omega

theorem staircase_bound (i : Fin d) : |staircase d i| ≤ (d : ℤ) := by
  rw [abs_le]
  unfold staircase
  omega

theorem twice_imbalance (b : ℤ) (d : ℕ) :
    2 * imbalance (staircase d) b = |b+d| - |b-d| := by
  let f := fun k : ℕ ↦ |b - (d : ℤ) + 2 * (k : ℤ)|
  have h (j : Fin d) :
      2 * (if staircase d j < b then 1 else if b < staircase d j then -1 else 0 : ℤ) =
        f (j.val+1) - f j.val := by
    unfold f staircase
    rw [abs_eq_max_neg,abs_eq_max_neg]
    split_ifs <;> omega
  unfold imbalance
  rw [Finset.mul_sum,Finset.sum_congr rfl (fun j _ ↦ h j),
    Fin.sum_univ_eq_sum_range (fun k ↦ f (k+1) - f k),Finset.sum_range_sub]
  unfold f
  rw [show b - (d : ℤ) + 2 * (d : ℤ) = b + (d : ℤ) by omega]
  simp

theorem imbalance_eq {b : ℤ} (hb : |b| ≤ (d : ℤ)) :
    imbalance (staircase d) b = b := by
  have h := twice_imbalance b d
  rw [abs_le] at hb
  rw [abs_of_nonneg (by omega : 0 ≤ b+(d : ℤ)),abs_of_nonpos (by omega : b-(d : ℤ) ≤ 0)] at h
  omega

theorem rectangle_or_trapezoid {b : ℤ} (hb : |b| ≤ (d : ℤ)) :
    (∃ j : Fin d, staircase d j = b) ∨ (b - (d : ℤ)) % 2 = 0 := by
  rw [abs_le] at hb
  by_cases h : (b - (d : ℤ)) % 2 = 0
  · exact .inr h
  left
  refine ⟨⟨((d : ℤ) - 1 - b).toNat / 2,by omega⟩,?_⟩
  unfold staircase
  simp only
  omega

end Upq.Angular
