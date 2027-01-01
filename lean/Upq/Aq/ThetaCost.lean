import Upq.Aq.RowCost
import Upq.Aq.BlockBounds

/-! # The shifted norm and the center of the Levi -/

noncomputable section
open ClassicalFPP Finset Upq.Aq.BlockInduction
open scoped Classical
namespace Upq.Aq.Vogan.Data
variable {p q : ℕ} {D : Data p q}

/-- The common center in the two norm estimates. The additional
half-sum accounts for the compact shift in the norm. -/
def slope (D : Data p q) (k : Fin D.length) : ℝ :=
  D.lambda k + (D.trace k : ℝ)/2

abbrev diagonal (D : Data p q) (k : Fin D.length) : ℂ := D.slope k

theorem Standard.diagonal_mono (h : D.Standard) : Monotone (fun k ↦ (D.diagonal k).re) := by
  intro i j hij
  have ht : D.trace i ≤ D.trace j := by
    rw [D.trace_eq,D.trace_eq]
    exact add_le_add (D.shift_mono D.r hij) (D.shift_mono D.s hij)
  exact add_le_add (h.positive.monotone hij) (div_le_div_of_nonneg_right
    (Int.cast_le.mpr ht) (by norm_num))

theorem diagonal_value (D : Data p q) (μ : UnitaryWeight p q) :
    (value (d := D.datum) D.diagonal μ).re =
      (∑ i, μ.top i * D.slope (D.top i)) + ∑ j, μ.bottom j * D.slope (D.bottom j) := by
  rw [value,← Equiv.sum_comp (finSumFinEquiv (m := p) (n := q)), Fintype.sum_sum_type]
  simp [UnitaryWeight.matrixEntry,UnitaryBlockDatum.coordinateBlock,diagonal,datum,Complex.re_sum]

set_option maxHeartbeats 600000 in
theorem Standard.cost_le (h : D.Standard) (ν : Dominant p q)
    (hb : (value (d := D.datum) D.diagonal D.datum.lowestWeight).re ≤
      (value (d := D.datum) D.diagonal ν.val).re) :
    D.weight.cost ≤ ν.val.cost := by
  let u := fun k ↦ D.a k + D.shift D.s k
  let v := fun k ↦ D.b k + D.shift D.r k
  have h₁ (k) : |(u k : ℝ) + D.shift D.r k - D.slope k| ≤ 1/2 := by
    simp only [u,slope,lambda,central,angular,D.trace_eq,Int.cast_add,abs_le]
    rcases h.difference k with e|e|e <;> rw [e] <;> push_cast <;> constructor <;> linarith
  have h₂ (k) : |(v k : ℝ) + D.shift D.s k - D.slope k| ≤ 1/2 := by
    simp only [v,slope,lambda,central,angular,D.trace_eq,Int.cast_add,abs_le]
    rcases h.difference k with e|e|e <;> rw [e] <;> push_cast <;> constructor <;> linarith
  have ht := Row.bound h.rows h.top u D.slope h₁ ν.val.top ν.property.1 ν.property.2.2.1
  have hs := Row.bound h.columns h.bottom v D.slope h₂ ν.val.bottom ν.property.2.1 ν.property.2.2.2
  rw [D.diagonal_value,D.diagonal_value,h.weight_eq] at hb
  simp only [sub_mul,sum_sub_distrib] at ht hs
  unfold UnitaryWeight.cost
  dsimp only [weight,u,v] at *
  linarith only [ht,hs,hb]

end Upq.Aq.Vogan.Data
end
