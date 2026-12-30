import Upq.FrontNull

/-! # The lower row of blocks in the two triangular factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)
variable {M}

theorem tail_up (hv : ∀ j, v (S.old j) = B.lowerEnd j) (x : M.Bundle) (z : ℝ) :
    M.restrictBundle S.old (C.up M v z x) =
      B.up (M.subrank S.old) B.lowerEnd z (M.restrictBundle S.old x) := by
  apply (M.subrank S.old).bundle_ext
  intro i
  rw [restrictBundle_apply,up_apply,up_apply,hv,S.sum]
  simp only [S.after,if_false,sum_const_zero,zero_add,S.old_lt]
  rfl

theorem tail_down (hu : ∀ j, u (S.old j) = B.upperEnd j) (x : M.Bundle) (z : ℝ) :
    M.restrictBundle S.old (C.down M u z x) =
      B.down (M.subrank S.old) B.upperEnd z (M.restrictBundle S.old x) -
      S.T M (M.restrictBundle S.head x) := by
  apply (M.subrank S.old).bundle_ext
  intro i
  rw [restrictBundle_apply,down_apply,map_sub,down_apply,hu,S.sum,T_apply,map_sum]
  simp only [S.before,if_true,S.old_lt]
  rw [add_comm (∑ j : Fin g, _),← sub_sub]
  rfl

theorem tail_product (hu : ∀ j, u (S.old j) = B.upperEnd j)
    (hv : ∀ j, v (S.old j) = B.lowerEnd j) (x : M.Bundle) (z : ℝ) :
    M.restrictBundle S.old (C.oriented M u v z x) =
      B.P (M.subrank S.old) z (M.restrictBundle S.old x) -
      S.T M (M.restrictBundle S.head (C.up M v z x)) := by
  rw [oriented,Module.End.mul_apply,S.tail_down hu,S.tail_up hv,← oriented_P]
  rfl

end FrontSplit
end Upq.Angular.Order
