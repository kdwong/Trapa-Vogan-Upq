import AlgebraicFPP.UnitaryRowContribution

/-! The grading determined by the centers of the shifted compact rows. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

variable (d : UnitaryBlockDatum p q)

/-- For each block, the common center of the two shifted compact
rows before the orientation adjustment. -/
def costGrade (k : Fin d.length) : ℝ := (d.block k).content + d.rhoRadical k

theorem costGrade_strict (hd : d.IsValid) : StrictMono d.costGrade := by
  intro i j hij
  apply add_lt_add_of_lt_of_le (hd.2.1 hij)
  unfold rhoRadical
  refine sub_le_sub (div_le_div_of_nonneg_right ?_ (by norm_num))
    (div_le_div_of_nonneg_right ?_ (by norm_num))
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases h : k < i
    · rw [if_pos h,if_pos (h.trans hij)]
    rw [if_neg h]
    split <;> positivity
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases h : j < k
  · rw [if_pos h,if_pos (hij.trans h)]
  rw [if_neg h]
  split <;> positivity

theorem costGrade_rows (hd : d.IsValid) (k : Fin d.length) :
    let a := (d.block k).content - d.rhoRadical k
    a + d.noncompactShift true k + rowContribution d.topBlock k = d.costGrade k ∧
    a + d.noncompactShift false k + rowContribution d.bottomBlock k = d.costGrade k := by
  have ht : rowContribution d.topBlock k = d.noncompactShift false k :=
    rowContribution_eq d.topBlock (fun j ↦ (d.block j).topSize) hd.2.2.1 k
  have hb : rowContribution d.bottomBlock k = d.noncompactShift true k :=
    rowContribution_eq d.bottomBlock (fun j ↦ (d.block j).bottomSize) hd.2.2.2.1 k
  have split_sum (P : Prop) [Decidable P] (x y : ℝ) :
      (if P then x + y else 0) = (if P then x else 0) + (if P then y else 0) := by
    split <;> simp
  rw [ht,hb]
  simp only [costGrade,rhoRadical,noncompactShift,split_sum,Finset.sum_add_distrib,
    Bool.false_eq_true,if_false,if_true]
  constructor <;> ring

end UnitaryBlockDatum

end ClassicalFPP
