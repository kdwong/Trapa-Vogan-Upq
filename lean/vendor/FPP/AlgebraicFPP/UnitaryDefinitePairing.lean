import AlgebraicFPP.UnitaryDefiniteSeparation

/-! The explicit dual basis, including all unmatched axes. -/
noncomputable section
open Matrix Finset ClassicalFPP.UnitaryRows
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  (o : Fin (p+q) ≃ d.SplitSlot)
local notation "I" => Fin (p+q)

theorem column_point (hd : d.IsValid) (a b : d.DefiniteAxis) :
    d.axisColumn o b (d.axisPoint o a) =
      if d.axisPoint o a = d.axisPoint o b then 1 else 0 := by
  unfold axisColumn
  by_cases h : d.axisPaired b
  · rw [if_pos h,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (d.axis_ne_mirror o hd h a)]
    simp [Pi.single_apply,eq_comm]
  rw [if_neg h,add_zero]
  simp [Pi.single_apply,eq_comm]

theorem column_mirror (hd : d.IsValid) (a b : d.DefiniteAxis) (ha : d.axisPaired a) :
    d.axisColumn o b (d.mirror o (d.axisPoint o a)) =
      if d.axisPoint o a = d.axisPoint o b then axisSign b.2.1 else 0 := by
  have e := (d.axis_ne_mirror o hd ha b).symm
  rw [axisColumn,Pi.add_apply,Pi.single_eq_of_ne e,zero_add]
  by_cases h : d.axisPoint o a = d.axisPoint o b
  · rw [if_pos h,if_pos (d.paired_of_point o h ha),h,Pi.smul_apply,Pi.single_eq_same,
      smul_eq_mul,mul_one]
  rw [if_neg h]
  have hn : d.mirror o (d.axisPoint o a) ≠ d.mirror o (d.axisPoint o b) :=
    fun he ↦ h (d.axis_mirror_inj o he)
  split
  · rw [Pi.smul_apply,Pi.single_eq_of_ne hn,smul_zero]
  rfl

theorem axis_dual_dot (hd : d.IsValid) (a b : d.DefiniteAxis) :
    d.axisDual o a ⬝ᵥ d.axisColumn o b = if a = b then 1 else 0 := by
  rw [axisDual,smul_dotProduct,axisColumn,add_dotProduct,single_dotProduct,one_mul,
    d.column_point o hd]
  by_cases ha : d.axisPaired a
  · rw [if_pos ha,if_pos ha,smul_dotProduct,single_dotProduct,one_mul,d.column_mirror o hd a b ha]
    by_cases he : a = b
    · subst b
      simp only [if_pos rfl,smul_eq_mul]
      norm_num [axisSign_sq] <;> rw [axisSign_sq] <;> norm_num
    rw [if_neg he]
    by_cases hp : d.axisPoint o a = d.axisPoint o b
    · have hr : a.2.1 ≠ b.2.1 := fun h ↦ he (d.axis_eq_of_point o hp h)
      have hn : axisSign b.2.1 = -axisSign a.2.1 := by
        rw [show b.2.1 = !a.2.1 by revert hr; cases a.2.1 <;> cases b.2.1 <;> simp,
          axisSign_not]
      simp only [if_pos hp,smul_eq_mul,hn,mul_neg,axisSign_sq]
      <;> simp
    simp [hp]
  rw [if_neg ha,if_neg ha,zero_dotProduct,add_zero,one_smul]
  by_cases hp : d.axisPoint o a = d.axisPoint o b
  · have hr : a.2.1 = b.2.1 := Classical.byContradiction fun h ↦ ha (d.paired_opposite o hp h)
    rw [d.axis_eq_of_point o hp hr,if_pos rfl,if_pos rfl]
  have h : a ≠ b := fun e ↦ hp (congrArg (d.axisPoint o) e)
  rw [if_neg h,if_neg hp]

end UnitaryBlockDatum

end ClassicalFPP
