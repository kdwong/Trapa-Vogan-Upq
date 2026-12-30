import AlgebraicFPP.UnitaryDefinitePairing

/-! Bounds for the support of a definite column in the split ordering. -/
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

local notation "J" => d.DefiniteAxis

theorem point_iff {a b : J} (h : a.1 = b.1) :
    d.axisPoint o a = d.axisPoint o b ↔ a.2.2.val = b.2.2.val := by
  constructor
  · intro he
    rw [← (d.order_axis o a).2,he,(d.order_axis o b).2]
  obtain ⟨k,r,i⟩ := a
  obtain ⟨l,s,j⟩ := b
  change k = l at h
  subst l
  intro e
  apply o.injective
  simp only [axisPoint,o.apply_symm_apply]
  exact congrArg (Sigma.mk k) (Fin.ext e)

theorem column_range (hd : d.IsValid) {a : J} {i : I} (hi : d.axisColumn o a i ≠ 0) :
    a.2.2.val ≤ (o i).2.val ∧
    (o i).2.val ≤ (d.block a.1).topSize + (d.block a.1).bottomSize - (a.2.2.val+1) := by
  have ht := (d.axis_width hd a).1
  have hl := a.2.2.isLt
  unfold blockRowSize at hl
  have hp : a.2.2.val ≤ (d.block a.1).topSize + (d.block a.1).bottomSize -
      (a.2.2.val+1) := by split at hl <;> omega
  by_cases he : i = d.axisPoint o a
  · rw [he,(d.order_axis o a).2]
    exact ⟨le_rfl,hp⟩
  by_cases hf : i = d.mirror o (d.axisPoint o a)
  · rw [hf,(d.reflected_axis o a).2]
    exact ⟨hp,le_rfl⟩
  exfalso
  apply hi
  unfold axisColumn
  split <;> simp [Pi.single_apply,he,hf]

theorem opposite_column {a b : J} (he : d.axisPoint o a = d.axisPoint o b)
    (hr : a.2.1 ≠ b.2.1) :
    d.axisColumn o a + d.axisColumn o b = (2 : ℂ) • Pi.single (d.axisPoint o a) 1 ∧
    d.axisDual o a - d.axisDual o b =
      axisSign a.2.1 • Pi.single (d.mirror o (d.axisPoint o a)) 1 := by
  have ha := d.paired_opposite o he hr
  have hb := d.paired_opposite o he.symm hr.symm
  have hs : axisSign b.2.1 = -axisSign a.2.1 := by
    rw [show b.2.1 = !a.2.1 by revert hr; cases a.2.1 <;> cases b.2.1 <;> simp,
      axisSign_not]
  simp only [axisDual,axisColumn,if_pos ha,if_pos hb,← he,hs]
  constructor <;> module

end UnitaryBlockDatum

end ClassicalFPP
