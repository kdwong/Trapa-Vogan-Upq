import Upq.OrientedPolynomial
import Upq.PrependSwap

/-! # Interchanging the endpoints of the last inducing row -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order

theorem earlier_asymm {i j : Fin n} (h : A.earlier i j) : ¬ A.earlier j i := lt_asymm h

@[simp] theorem not_earlier_self (A : Order n) (i : Fin n) : ¬ A.earlier i i := lt_irrefl _

variable (A) (x : Row) (a c : ℤ) (k : Fin (n+1))

def frontP (M : Space (n+1)) (z : ℝ) :=
  (A.prepend x k).oriented M (frontWeight A.upperEnd a) (frontWeight A.lowerEnd c) z

theorem front_sum (h : a+c = x.γ) :
    frontWeight A.upperEnd a + frontWeight A.lowerEnd c = (A.prepend x k).γ := by
  rw [prepend_γ]
  funext i
  induction i using Fin.cases <;> simp [h,γ,upperEnd,lowerEnd,Row.γ]

theorem prepend_P (M : Space (n+1)) (z : ℝ) :
    (A.prepend x k).P M z = A.frontP x x.u x.v k M z := by
  have hu : (A.prepend x k).upperEnd = frontWeight A.upperEnd x.u := by
    funext i
    induction i using Fin.cases <;> simp [upperEnd]
  have hv : (A.prepend x k).lowerEnd = frontWeight A.lowerEnd x.v := by
    funext i
    induction i using Fin.cases <;> simp [lowerEnd]
  rw [← oriented_P,hu,hv]
  rfl

theorem finish_up (z : ℝ) (p : M.Bundle) :
    M.component 0 ((A.prepend x (Fin.last n)).up M (frontWeight A.lowerEnd c) z p) =
      ((z:ℂ)-c) • M.component 0 p := by
  rw [up_apply,front_zero,Fin.sum_univ_succ]
  simp [fun i ↦ earlier_asymm (A.prepend_finish x i)]

theorem finish_swap (M : Space (n+1)) (z : ℝ) :
    A.frontP x a c (Fin.last n) M z = A.frontP x c a (Fin.last n) M z := by
  let B := A.prepend x (Fin.last n)
  have hu (i : Fin n) (p : M.Bundle) :
      M.component i.succ (B.up M (frontWeight A.lowerEnd c) z p) =
      M.component i.succ (B.up M (frontWeight A.lowerEnd a) z p) := by
    rw [up_apply,up_apply,front_old,front_old]
  apply LinearMap.ext
  intro p
  apply M.bundle_ext
  intro i
  unfold frontP oriented
  rw [Module.End.mul_apply,Module.End.mul_apply,down_apply,down_apply,Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  dsimp [B] at hu
  induction i using Fin.cases with
  | zero =>
    simp only [front_zero,A.finish_up x,not_earlier_self,if_false,hu]
    rw [smul_comm]
  | succ i =>
    simp only [front_old,hu,if_neg (earlier_asymm (A.prepend_finish x i))]

end Order
end Upq.Angular
