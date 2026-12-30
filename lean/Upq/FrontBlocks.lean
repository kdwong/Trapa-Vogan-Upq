import Upq.FrontOriented

/-! # The two components after moving the marked row to the front -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}
variable {x : Row} {k : Fin (n+1)}

variable (A M x u v a c) (z : ℝ) (y : M.Bundle)

theorem up_zero :
    M.component 0 ((A.prepend x 0).up M (frontWeight v c) z y) =
    ((z:ℂ)-c) • M.component 0 y - M.rowContraction 0 (M.remainder 0 y) := by
  rw [up_apply,Fin.sum_univ_succ,M.contraction_apply]
  simp only [front_zero,not_earlier_self,if_false,zero_add,A.prepend_start x,if_true,
    M.remainder_apply,Fin.zero_succAbove]

theorem down_zero :
    M.component 0 ((A.prepend x 0).down M (frontWeight u a) z y) = ((z:ℂ)-a) • M.component 0 y := by
  rw [down_apply,Fin.sum_univ_succ]
  simp [fun i ↦ earlier_asymm (A.prepend_start x i)]

theorem up_rest :
    M.remainder 0 ((A.prepend x 0).up M (frontWeight v c) z y) =
    A.up (M.omitAt 0) v z (M.remainder 0 y) := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [M.remainder_apply,Fin.zero_succAbove,up_apply,Fin.sum_univ_succ,up_apply,
    if_neg (earlier_asymm (A.prepend_start x i)),zero_add]
  simp only [front_old,prepend_earlier,M.remainder_apply,Fin.zero_succAbove]

theorem down_rest :
    M.remainder 0 ((A.prepend x 0).down M (frontWeight u a) z y) =
    A.down (M.omitAt 0) u z (M.remainder 0 y) - M.rowExpansion 0 (M.component 0 y) := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [M.remainder_apply,Fin.zero_succAbove,down_apply,Fin.sum_univ_succ,map_sub,
    down_apply,if_pos (A.prepend_start x i),M.expansion_apply,sub_add_eq_sub_sub,sub_right_comm]
  simp only [front_old,prepend_earlier,M.remainder_apply,Fin.zero_succAbove]

theorem front_blocks :
    let s := ((z:ℂ)-c) • M.component 0 y - M.rowContraction 0 (M.remainder 0 y)
    M.component 0 (A.marked M x u v a c 0 z y) = ((z:ℂ)-a) • s ∧
    M.remainder 0 (A.marked M x u v a c 0 z y) =
      A.oriented (M.omitAt 0) u v z (M.remainder 0 y) - M.rowExpansion 0 s := by
  simp only [marked,oriented,Module.End.mul_apply,up_zero,down_zero,down_rest,up_rest,and_self]

end Order
end Upq.Angular
