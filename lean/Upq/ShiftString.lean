import Upq.ShiftAverage
import Mathlib.Tactic.Module
import Upq.WeightSpectrum
import Upq.TensorColumn

/-! # The root Casimir on the two tensor coordinates -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n m : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V} {t : ℝ}

variable (hij : i ≠ j) (ha : γ j ≤ γ i)
include hij ha

theorem shift_gap : (γ + box i) j ≤ (γ + box i) i ∧
    diff (γ+box i) i j = diff γ i j + 1 := by
  simp only [Pi.add_apply,box,ite_true,if_neg hij.symm,add_zero,diff]
  omega

variable (hl : L.Rational) (hx : L.String γ i j m x)
include hl hx

theorem shift_casimir_first :
    L.defining.casimir (γ+box i) i j (L.insertAt i x) =
      (level (diff γ i j) m : ℂ) • L.insertAt i x + L.insertAt j (L.E i j x) := by
  have he := hx.2
  rw [hl.casimir_of_le ha,Module.End.mul_apply] at he
  rw [hl.defining.casimir_of_le (shift_gap hij ha).1,Module.End.mul_apply,
    insert_action,if_neg hij.symm,add_zero,insert_action,if_pos rfl,he,map_smul]

theorem shift_casimir_second :
    L.defining.casimir (γ+box i) i j (L.insertAt j (L.E i j x)) =
      (level (diff γ i j) m : ℂ) • L.insertAt i x +
      ((level (diff γ i j) m : ℂ) - diff γ i j - 1) • L.insertAt j (L.E i j x) := by
  have he := hx.2
  rw [hl.casimir_of_le ha,Module.End.mul_apply] at he
  have he' := hl.eigen_power hij hx.1 he 1
  have hd : (diff γ i j : ℂ) = (γ i : ℂ) - γ j := by
    rw [← Int.cast_sub,← Int.natAbs_of_nonneg (sub_nonneg.mpr ha),Int.cast_natCast]
    rfl
  rw [pow_one,Nat.cast_one,one_mul,← hd] at he'
  rw [hl.defining.casimir_of_le (shift_gap hij ha).1,Module.End.mul_apply,insert_action,
    if_pos rfl,map_add,insert_action,if_neg hij,add_zero,insert_action,if_pos rfl,
    he',he,map_smul,map_smul]
  module

end Upq.Angular.Space
