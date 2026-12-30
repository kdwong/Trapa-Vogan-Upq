import Upq.OmitOpposition
import Upq.FrontOrientation

/-! # The matrix of the auxiliary action with the marked row first -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order
variable (A) (M) (x) (j) (z : ℝ) (v : M.Bundle)

theorem upper_marked :
    M.component j ((A.adjoinAt x j 0).T M z v) =
      ((z:ℂ)-x.v) • M.component j v - M.rowContraction j (M.remainder j v) := by
  rw [← up_eq,up_apply,Fin.sum_univ_succAbove _ j,M.contraction_apply]
  simp only [lowerEnd,adjoin_new,not_earlier_self,if_false,zero_add,A.adjoin_first x j,if_true,
    M.remainder_apply]

theorem lower_marked :
    M.component j ((A.adjoinAt x j 0).U M z v) = ((z:ℂ)-x.u) • M.component j v := by
  rw [← down_eq,down_apply,Fin.sum_univ_succAbove _ j]
  simp [upperEnd,fun i ↦ earlier_asymm (A.adjoin_first x j i)]

theorem upper_other :
    M.remainder j ((A.adjoinAt x j 0).T M z v) = A.T (M.omitAt j) z (M.remainder j v) := by
  apply (M.omitAt j).bundle_ext
  intro i
  rw [M.remainder_apply,← up_eq,← up_eq,up_apply,Fin.sum_univ_succAbove _ j,up_apply,
    if_neg (earlier_asymm (A.adjoin_first x j i)),zero_add]
  simp only [lowerEnd,adjoin_old,adjoin_earlier,M.remainder_apply]

theorem lower_other :
    M.remainder j ((A.adjoinAt x j 0).U M z v) =
      A.U (M.omitAt j) z (M.remainder j v) - M.rowExpansion j (M.component j v) := by
  apply (M.omitAt j).bundle_ext
  intro i
  rw [M.remainder_apply,← down_eq,← down_eq,down_apply,Fin.sum_univ_succAbove _ j,map_sub,
    down_apply,if_pos (A.adjoin_first x j i),M.expansion_apply,sub_add_eq_sub_sub,sub_right_comm]
  simp only [upperEnd,adjoin_old,adjoin_earlier,M.remainder_apply]

theorem marked_matrix :
    let w := ((z:ℂ)-x.v) • M.component j v - M.rowContraction j (M.remainder j v)
    M.component j ((A.adjoinAt x j 0).P M z v) = ((z:ℂ)-x.u) • w ∧
    M.remainder j ((A.adjoinAt x j 0).P M z v) =
      A.P (M.omitAt j) z (M.remainder j v) - M.rowExpansion j w := by
  simp only [P,Module.End.mul_apply,lower_marked,upper_marked,lower_other,upper_other,and_self]

end Order
end Upq.Angular
