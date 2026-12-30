import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiniteChange

/-! The sign and mirror of an unpaired axis. -/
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

theorem axis_middle (hd : d.IsValid) (a : d.DefiniteAxis) (ha : ¬ d.axisPaired a) :
    2*a.2.2.val+1 = (d.block a.1).topSize + (d.block a.1).bottomSize ∧
      (a.2.1 = false ↔ (d.block a.1).topSize < (d.block a.1).bottomSize) := by
  have e := d.axis_width hd a
  have hn := (hd.1 a.1).1
  have ht := a.2.2.isLt
  unfold blockRowSize at ht
  have hn' := mt e.2.mpr ha
  have he := e.1
  constructor
  · omega
  unfold axisPaired at ha
  split at ht
  · rename_i h
    simp [h]
    omega
  · rename_i h
    have h₀ : a.2.1 = false := Bool.not_eq_true _ |>.mp h
    simp [h₀]
    omega

theorem axis_fixed (hd : d.IsValid) (a : d.DefiniteAxis) (ha : ¬ d.axisPaired a) :
    d.mirror o (d.axisPoint o a) = d.axisPoint o a := by
  have h := (d.axis_middle hd a ha).1
  apply o.injective
  rw [d.order_mirror,axisPoint,o.apply_symm_apply]
  unfold mirrorSlot
  congr 1
  apply Fin.ext
  rw [Fin.val_rev]
  change (d.block a.1).topSize + (d.block a.1).bottomSize - (a.2.2.val+1) = a.2.2.val
  omega

theorem axis_gram_entry (hd : d.IsValid) (a : d.DefiniteAxis) (ha : ¬ d.axisPaired a) :
    d.splitGram o (d.axisPoint o a) (d.axisPoint o a) = axisSign a.2.1 := by
  obtain ⟨h₁,h₂⟩ := d.axis_middle hd a ha
  rw [splitGram]
  rw [(d.order_axis o a).2,(d.order_axis o a).1]
  simp only [true_and,show a.2.2.val + a.2.2.val + 1 =
    (d.block a.1).topSize + (d.block a.1).bottomSize by omega,if_true,← h₂]
  cases a.2.1 <;> simp [axisSign]

theorem axis_gram (hd : d.IsValid) (a : d.DefiniteAxis) :
    d.splitGram o *ᵥ d.axisColumn o a = axisSign a.2.1 • d.axisColumn o a ∧
      d.axisDual o a ᵥ* d.splitGram o = axisSign a.2.1 • d.axisDual o a := by
  by_cases ha : d.axisPaired a
  · exact d.axis_gram_paired o a ha
  have hm := d.axis_fixed o hd a ha
  simp only [axisDual,axisColumn,if_neg ha,one_smul,add_zero,
    Matrix.mulVec_single_one,Matrix.single_one_vecMul]
  constructor
  · ext i
    change d.splitGram o i (d.axisPoint o a) = _
    by_cases e : i = d.axisPoint o a
    · rw [e,d.axis_gram_entry o hd a ha,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    rw [Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero,d.splitGram_off]
    intro h
    exact e ((d.mirror_involutive o i).symm.trans ((congrArg (d.mirror o) h.symm).trans hm))
  ext i
  change d.splitGram o (d.axisPoint o a) i = _
  by_cases e : i = d.axisPoint o a
  · rw [e,d.axis_gram_entry o hd a ha,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  rw [Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero,d.splitGram_off]
  rwa [hm]

end UnitaryBlockDatum

end ClassicalFPP
