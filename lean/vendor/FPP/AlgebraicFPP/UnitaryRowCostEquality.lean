import AlgebraicFPP.UnitaryRowCostBound

/-! The equality case of the estimate for a dominant integral row. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

open private ClassicalFPP.UnitaryWeight.gap_product from AlgebraicFPP.UnitaryRowCost

/-- Equality forces constancy on each block. The common value is
the prescribed value or its reflection about the shifted center. -/
theorem row_cost_equality (b : Fin n → Fin m) (hb : Antitone b)
    (a c : Fin m → ℝ) (ha : ∀ i, ∃ j : ℤ, a (b i) = j)
    (hc : ∀ k, -1 ≤ 2 * (a k + rowContribution b k - c k) ∧
      2 * (a k + rowContribution b k - c k) ≤ 1)
    (x : Fin n → ℝ) (hx : Antitone x) (hxi : ∀ i, ∃ j : ℤ, x i = j)
    (h : (∑ i : Fin n, (x i + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2) +
      2 * (∑ i, a (b i) * c (b i)) ≤
    (∑ i : Fin n, (a (b i) + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2) +
      2 * (∑ i, x i * c (b i))) :
    ∃ s : Fin m → Bool, ∀ i,
      x i = if s (b i) then 2 * (c (b i) - rowContribution b (b i)) - a (b i)
        else a (b i) := by
  let y (k) := 2 * (c k - rowContribution b k) - a k
  let g (i) := (x i - a (b i)) * (x i - y (b i))
  let u (i) := (x i - a (b i)) * ((n : ℝ) - 1 - 2 * i.val - rowContribution b (b i))
  have hg (i) : 0 ≤ g i := by
    refine ClassicalFPP.UnitaryWeight.gap_product (b := y (b i)) ?_ (ha i) (hxi i)
    dsimp only [y]
    constructor <;> linarith only [(hc (b i)).1,(hc (b i)).2]
  have hid : (∑ i, g i) + 2 * (∑ i, u i) +
      (∑ i : Fin n, (a (b i) + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2) +
      2 * (∑ i, x i * c (b i)) =
      (∑ i : Fin n, (x i + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2) +
      2 * (∑ i, a (b i) * c (b i)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g,u,y]
    ring
  have hgn : 0 ≤ ∑ i, g i := Finset.sum_nonneg (fun i _ ↦ hg i)
  have hu := within_row_estimate b hb a x hx
  have hun : 0 ≤ ∑ i, u i := hu.1
  have hu0 : (∑ i, u i) = 0 := by linarith only [hgn,hun,hid,h]
  have hg0 : (∑ i, g i) = 0 := by linarith only [hgn,hun,hid,h]
  let flip (k) := ∃ i, b i = k ∧ x i ≠ a k
  refine ⟨fun k ↦ decide (flip k),?_⟩
  intro i
  split
  next hf =>
      obtain ⟨j,hj,hxj⟩ := (show flip (b i) from of_decide_eq_true hf)
      have hi : x i ≠ a (b i) := by
        rw [hu.2 hu0 i j hj.symm]
        exact hxj
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hg k)).mp hg0 i (Finset.mem_univ i)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left (sub_ne_zero.mpr hi))
  next hf =>
    exact Classical.byContradiction fun hi ↦ hf (decide_eq_true (show flip (b i) from ⟨i,rfl,hi⟩))

end UnitaryBlockDatum

end ClassicalFPP
