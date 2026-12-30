import Upq.DualHead

/-! # Vanishing of the new coordinates at the chain endpoint -/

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

theorem co_up_component (z : ℝ) (i j : Fin g) (hne : i ≠ j) :
    M.E (Y.S.head i) (Y.S.head j)
      (M.component (Y.S.head j) ((A.reorder Y.σ).coUp M Y.u z x)) =
    M.component (Y.S.head i) ((A.reorder Y.σ).coUp M Y.u z x) := by
  rw [Y.dual_head hm hx hh,Y.dual_head hm hx hh,map_add,map_smul,
    Y.co_component hm hx hh i j hne,if_pos rfl,map_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have he := hm.bracket (Y.S.head i) (Y.S.head j) (Y.S.head j) (Y.S.old k)
    (M.component (Y.S.old k) x)
  rwa [Y.co_component hm hx hh i j hne,if_neg (Y.S.ne j k),map_zero,sub_zero,
    if_pos rfl,if_neg (Y.S.ne i k),sub_zero] at he

theorem no_head (i : Fin g) :
    M.component (Y.S.head i) ((A.reorder Y.σ).coOriented M Y.u Y.v (a+1) x) = 0 := by
  let y := (A.reorder Y.σ).coUp M Y.u ((a:ℝ)+1) x
  rw [coOriented,Module.End.mul_apply,coDown_apply,Y.first_v,Y.S.sum]
  simp only [Y.S.lt,Y.S.after,ite_false,sum_const_zero,add_zero]
  rw [← sum_filter]
  have he : (∑ j with j < i, M.E (Y.S.head i) (Y.S.head j) (M.component (Y.S.head j) y)) =
      ∑ _j ∈ Iio i, M.component (Y.S.head i) y := by
    have e : univ.filter (· < i) = Iio i := by ext; simp
    rw [e]
    exact sum_congr rfl fun j hj ↦ Y.co_up_component hm hx hh _ i j (mem_Iio.mp hj).ne.symm
  rw [he,sum_const,Fin.card_Iio,← Nat.cast_smul_eq_nsmul ℂ]
  dsimp only [y]
  push_cast
  module

end DetOrder
end Upq.Angular.Order
