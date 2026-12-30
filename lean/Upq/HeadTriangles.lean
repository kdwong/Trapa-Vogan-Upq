import Upq.HeadPair
import Upq.FrontOrientation

/-! # The two triangular actions in the two summands of Lemma 11.2 -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
variable (A) (x : Row) {b : ℤ} (F : L.HeadFace M b)

theorem head_up (c : ℤ) (z : ℝ) (p q : L.Bundle) :
    (A.prepend x 0).up M (frontWeight A.lowerEnd c) z (F.pair p q) =
      F.pair (((z:ℂ)-c) • p - q) (A.T L z q) := by
  apply M.bundle_ext
  intro i
  rw [up_apply,Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero =>
    simp only [front_zero,F.pair_zero,not_earlier_self,if_false,zero_add,F.pair_succ,
      A.prepend_start x,if_true,map_sub,map_smul]
    rw [F.lower_apply q]
  | succ i =>
    rw [front_old,F.pair_succ,if_neg (earlier_asymm (A.prepend_start x i)),zero_add,
      F.pair_succ,← up_eq,up_apply,map_sub,map_smul,map_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [F.pair_succ,F.old,A.prepend_earlier,apply_ite F.f,map_zero]

variable (hm : M.Rational)
include hm

theorem head_down (a : ℤ) (z : ℝ) (p q : L.Bundle) :
    (A.prepend x 0).down M (frontWeight A.upperEnd a) z (F.pair p q) =
      F.pair (((z:ℂ)-a) • p) (A.U L z q - L.K b p) := by
  apply M.bundle_ext
  intro i
  rw [down_apply,Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero =>
    simp [fun i ↦ earlier_asymm (A.prepend_start x i)]
  | succ i =>
    rw [front_old,F.pair_succ,if_pos (A.prepend_start x i),F.pair_zero,F.cross_lower hm,
      F.pair_succ,map_sub,map_sub,← down_eq,down_apply,map_sub,map_smul,map_sum,
      add_comm (F.f _),← sub_sub]
    congr 2
    apply sum_congr rfl
    intro j _
    simp only [F.pair_succ,F.old,A.prepend_earlier,apply_ite F.f,map_zero]

theorem head_action (a c : ℤ) (z : ℝ) (p q : L.Bundle) :
    A.frontP x a c 0 M z (F.pair p q) =
      F.pair (((z:ℂ)-a) • (((z:ℂ)-c) • p - q))
        (A.P L z q - L.K b (((z:ℂ)-c) • p - q)) := by
  rw [frontP,oriented,Module.End.mul_apply,A.head_up x F,A.head_down x F hm]
  rfl

end Order
end Upq.Angular
