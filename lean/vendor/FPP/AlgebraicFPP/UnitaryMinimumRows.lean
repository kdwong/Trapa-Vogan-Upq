import AlgebraicFPP.UnitaryOrientedCompactRows
import AlgebraicFPP.UnitaryRowCostEquality

/-! Each row of a weight attaining the bound has the form given by a choice of orientations. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

variable (d : UnitaryBlockDatum p q)

/-- First allow the two compact rows to choose their orientations
independently. Their choices must subsequently agree by the trace on
each block. -/
theorem minimum_rows (hd : d.IsValid) (μ : UnitaryWeight p q)
    (hμ : μ.IsDominantIntegral)
    (hc : d.rowEvaluation d.lowestWeight d.costGrade = d.rowEvaluation μ d.costGrade)
    (hcost : μ.cost ≤ d.lowestWeight.cost) :
    ∃ s t : Fin d.length → Bool,
      (∀ i, μ.top i = (d.orient s).topRowValue (d.topBlock i)) ∧
      ∀ j, μ.bottom j = (d.orient t).bottomRowValue (d.bottomBlock j) := by
  have ht (k) : -1 ≤ 2 * (d.topRowValue k + rowContribution d.topBlock k - d.costGrade k) ∧
      2 * (d.topRowValue k + rowContribution d.topBlock k - d.costGrade k) ≤ 1 := by
    have h := (d.costGrade_rows hd k).1
    dsimp only [topRowValue,UnitaryBlock.orientationOffset]
    cases (d.block k).shape <;> constructor <;> linarith
  have hb (k) : -1 ≤ 2 * (d.bottomRowValue k + rowContribution d.bottomBlock k - d.costGrade k) ∧
      2 * (d.bottomRowValue k + rowContribution d.bottomBlock k - d.costGrade k) ≤ 1 := by
    have h := (d.costGrade_rows hd k).2
    dsimp only [bottomRowValue,UnitaryBlock.orientationOffset]
    cases (d.block k).shape <;> constructor <;> linarith
  have hs := row_cost_bound d.topBlock hd.2.2.2.2.1 d.topRowValue d.costGrade
    hd.2.2.2.2.2.2.2.2.1 ht μ.top hμ.1 hμ.2.2.1
  have hv := row_cost_bound d.bottomBlock hd.2.2.2.2.2.1 d.bottomRowValue d.costGrade
    hd.2.2.2.2.2.2.2.2.2 hb μ.bottom hμ.2.1 hμ.2.2.2
  simp only [UnitaryWeight.cost,rowEvaluation,lowestWeight,topRowValue,bottomRowValue] at hc hcost hs hv
  obtain ⟨s,st⟩ := row_cost_equality d.topBlock hd.2.2.2.2.1 d.topRowValue d.costGrade
    hd.2.2.2.2.2.2.2.2.1 ht μ.top hμ.1 hμ.2.2.1 (by
      simp only [topRowValue]
      linarith only [hc,hcost,hv])
  obtain ⟨t,sb⟩ := row_cost_equality d.bottomBlock hd.2.2.2.2.2.1 d.bottomRowValue d.costGrade
    hd.2.2.2.2.2.2.2.2.2 hb μ.bottom hμ.2.1 hμ.2.2.2 (by
      simp only [bottomRowValue]
      linarith only [hc,hcost,hs])
  refine ⟨s,t,fun i ↦ ?_,fun j ↦ ?_⟩
  · rw [st,d.orient_top_row hd]
  · rw [sb,d.orient_bottom_row hd]

end UnitaryBlockDatum

end ClassicalFPP
