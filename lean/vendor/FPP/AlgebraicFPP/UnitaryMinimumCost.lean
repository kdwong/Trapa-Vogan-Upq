import AlgebraicFPP.UnitaryCostGrade
import AlgebraicFPP.UnitaryRowCostBound

/-! The compact norm inequality on the chamber of the prescribed weight. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

variable (d : UnitaryBlockDatum p q)

/-- Evaluation of a compact highest weight on the block diagonal. -/
def rowEvaluation (μ : UnitaryWeight p q) (b : Fin d.length → ℝ) : ℝ :=
  (∑ i, μ.top i * b (d.topBlock i)) + ∑ j, μ.bottom j * b (d.bottomBlock j)

theorem rowEvaluation_eq (μ : UnitaryWeight p q) (b : Fin d.length → ℝ) :
    (∑ i, μ.matrixEntry i * (b (d.coordinateBlock i) : ℂ)).re =
      d.rowEvaluation μ b := by
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [e,UnitaryWeight.matrixEntry,coordinateBlock,Equiv.symm_apply_apply,
    Sum.elim_inl,Sum.elim_inr,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.add_re,Complex.ofReal_re,rowEvaluation]

/-- The square of the compact norm is bounded below by its value at
the prescribed weight plus twice the increase on the central grading. -/
theorem cost_support (hd : d.IsValid) (μ : UnitaryWeight p q)
    (hμ : μ.IsDominantIntegral) :
    d.lowestWeight.cost + 2 * d.rowEvaluation μ d.costGrade ≤
      μ.cost + 2 * d.rowEvaluation d.lowestWeight d.costGrade := by
  let a (k : Fin d.length) := (d.block k).content - d.rhoRadical k +
    (d.block k).orientationOffset + d.noncompactShift true k
  let b (k : Fin d.length) := (d.block k).content - d.rhoRadical k -
    (d.block k).orientationOffset + d.noncompactShift false k
  have ht := row_cost_bound d.topBlock hd.2.2.2.2.1 a d.costGrade
    hd.2.2.2.2.2.2.2.2.1 (by
      intro k
      have h := (d.costGrade_rows hd k).1
      dsimp only [a,UnitaryBlock.orientationOffset]
      cases (d.block k).shape <;> constructor <;> linarith)
    μ.top hμ.1 hμ.2.2.1
  have hb := row_cost_bound d.bottomBlock hd.2.2.2.2.2.1 b d.costGrade
    hd.2.2.2.2.2.2.2.2.2 (by
      intro k
      have h := (d.costGrade_rows hd k).2
      dsimp only [b,UnitaryBlock.orientationOffset]
      cases (d.block k).shape <;> constructor <;> linarith)
    μ.bottom hμ.2.1 hμ.2.2.2
  unfold UnitaryWeight.cost rowEvaluation
  simp only [a,b,lowestWeight] at ht hb ⊢
  linarith only [ht,hb]

theorem minimum_cost (hd : d.IsValid) (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (h : d.rowEvaluation d.lowestWeight d.costGrade ≤ d.rowEvaluation μ d.costGrade) :
    d.lowestWeight.cost ≤ μ.cost := by
  linarith only [h,d.cost_support hd μ hμ]

end UnitaryBlockDatum

end ClassicalFPP
