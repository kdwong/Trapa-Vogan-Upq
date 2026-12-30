import Upq.DualTriangles

/-! # The determinant equations on a contragredient factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace DetOrder
variable (Y : DetOrder A B g a b)
variable (hm : M.Rational) {x : M.Bundle}
variable (hx : x ∈ M.contragredient.weight A.γ) (hh : (A.reorder Y.σ).blockHighest g M.contragredient x)
include hm hx hh

theorem co_component (i j : Fin g) (hne : i ≠ j) (k : Fin m) :
    M.E (Y.S.head i) (Y.S.head j) (M.component k x) =
      if Y.S.head j = k then M.component (Y.S.head i) x else 0 := by
  have he : M.contragredient.E (Y.S.head i) (Y.S.head j) x = 0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact hh _ _ (Y.S.initial j) ((Y.S.lt i j).mpr h)
    · exact opposite_equal hm.contragredient hx ((Y.character j).trans (Y.character i).symm)
        (hh _ _ (Y.S.initial i) ((Y.S.lt j i).mpr h))
  have hf := congrArg (M.component k) he
  rw [contragredient_apply,map_zero] at hf
  exact sub_eq_zero.mp hf

theorem dual_head (z : ℝ) (i : Fin g) :
    M.component (Y.S.head i) ((A.reorder Y.σ).coUp M Y.u z x) =
    ((z:ℂ)+(a-b)+g-1) • M.component (Y.S.head i) x +
      ∑ j, M.E (Y.S.head i) (Y.S.old j) (M.component (Y.S.old j) x) := by
  rw [coUp_apply,Y.first_u,Y.S.sum]
  simp only [Y.S.lt,Y.S.before,ite_true]
  rw [← sum_filter]
  have he : (∑ j with i < j, M.E (Y.S.head i) (Y.S.head j) (M.component (Y.S.head j) x)) =
      ∑ _j ∈ Ioi i, M.component (Y.S.head i) x := by
    have e : univ.filter (i < ·) = Ioi i := by ext; simp
    rw [e]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Y.co_component hm hx hh i j (mem_Ioi.mp hj).ne,if_pos rfl]
  rw [he,sum_const,Fin.card_Ioi,← Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_sub (by omega : i.val ≤ g-1),Nat.cast_sub (by have := i.isLt; omega : 1 ≤ g)]
  push_cast
  module

end DetOrder
end Upq.Angular.Order
