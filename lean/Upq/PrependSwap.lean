import Upq.PrependRow
import TauCeti.Data.Fin.Basic
import Mathlib.GroupTheory.Perm.Basic

/-! # Moving the inserted label one place at a time -/

noncomputable section
open Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order

theorem swap_skipping (i j : Fin n) :
    swap i.castSucc i.succ (i.succ.succAbove j) = i.castSucc.succAbove j :=
  swap_apply_eq_iff.mpr (Fin.swap_castSucc_succ_succAbove i j).symm

variable (A) (x : Row)

theorem prepend_swap (i : Fin n) :
    (A.prepend x i.castSucc).σ * swap i.castSucc i.succ = (A.prepend x i.succ).σ := by
  ext j
  rcases i.succ.eq_self_or_eq_succAbove j with h|⟨j,h⟩
  · rw [h,Perm.mul_apply,swap_apply_right,prepend_new_label,prepend_new_label]
  · rw [h,Perm.mul_apply,swap_skipping,prepend_old_label,prepend_old_label]

theorem prepend_adjacent (i : Fin n) :
    (A.prepend x i.castSucc).σ i.succ = (A.σ i).succ := by
  simpa using A.prepend_old_label x i.castSucc i

theorem prepend_start (i : Fin n) : (A.prepend x 0).earlier 0 i.succ := by
  rw [earlier,(Equiv.symm_apply_eq _).mpr (A.prepend_new_label x 0).symm]
  apply Fin.pos_of_ne_zero
  rw [Ne,Equiv.symm_apply_eq,prepend_new_label]
  exact Fin.succ_ne_zero _

theorem prepend_finish (i : Fin n) :
    (A.prepend x (Fin.last n)).earlier i.succ 0 := by
  rw [earlier,(Equiv.symm_apply_eq _).mpr (A.prepend_new_label x (Fin.last n)).symm]
  apply lt_of_le_of_ne (Fin.le_last _)
  rw [Ne,Equiv.symm_apply_eq,prepend_new_label]
  exact Fin.succ_ne_zero _

end Order
end Upq.Angular
