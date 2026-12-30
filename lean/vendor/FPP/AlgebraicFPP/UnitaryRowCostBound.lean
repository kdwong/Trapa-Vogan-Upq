import AlgebraicFPP.UnitaryRowContribution
import AlgebraicFPP.UnitaryRowCost

/-! The integral row estimate at a blockwise constant highest weight. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

open private ClassicalFPP.UnitaryWeight.gap_product from AlgebraicFPP.UnitaryRowCost

/-- On an integral row the slope $2c$ is permitted whenever $c$
differs from the shifted block center by at most one half. -/
theorem row_cost_bound (b : Fin n → Fin m) (hb : Antitone b)
    (a c : Fin m → ℝ) (ha : ∀ i, ∃ j : ℤ, a (b i) = j)
    (hc : ∀ k, -1 ≤ 2 * (a k + rowContribution b k - c k) ∧
      2 * (a k + rowContribution b k - c k) ≤ 1)
    (x : Fin n → ℝ) (hx : Antitone x) (hxi : ∀ i, ∃ j : ℤ, x i = j) :
    (∑ i : Fin n, (a (b i) + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2) +
      2 * (∑ i, x i * c (b i)) ≤
    (∑ i : Fin n, (x i + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2) +
      2 * (∑ i, a (b i) * c (b i)) := by
  have h (i : Fin n) :
      (a (b i) + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2 + 2 * (x i * c (b i)) +
          2 * ((x i - a (b i)) * ((n : ℝ) - 1 - 2 * i.val - rowContribution b (b i))) ≤
        (x i + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2 + 2 * (a (b i) * c (b i)) := by
    let y := 2 * (c (b i) - rowContribution b (b i)) - a (b i)
    have hy : a (b i) - 1 ≤ y ∧ y ≤ a (b i) + 1 := by
      dsimp only [y]
      constructor <;> linarith [(hc (b i)).1,(hc (b i)).2]
    have hp := ClassicalFPP.UnitaryWeight.gap_product hy (ha i) (hxi i)
    dsimp only [y] at hp
    nlinarith only [hp]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (within_row_pairing b hb a x hx))) hs

end UnitaryBlockDatum

end ClassicalFPP
