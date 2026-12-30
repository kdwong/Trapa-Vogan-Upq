import Upq.Passage
import Upq.MarkedTriangles

/-! # A marked row with independently oriented old pairs -/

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

def marked (A : Order n) (M : Space (n+1)) (x : Row) (u v : Weight n) (a c : ℤ)
    (k : Fin (n+1)) (z : ℝ) :=
  (A.prepend x k).oriented M (frontWeight u a) (frontWeight v c) z

theorem marked_P (A : Order n) (M : Space (n+1)) (x : Row) (k : Fin (n+1)) (z : ℝ) :
    A.marked M x A.upperEnd A.lowerEnd x.u x.v k z = (A.prepend x k).P M z :=
  (A.prepend_P x k M z).symm

theorem marked_weight (A : Order n) (x : Row) (u v : Weight n) (a c : ℤ)
    (k : Fin (n+1)) (z : ℝ) (hm : M.Rational) {y : M.Bundle}
    (hy : y ∈ M.defining.weight (frontWeight A.γ x.γ)) :
    A.marked M x u v a c k z y ∈ M.defining.weight (frontWeight A.γ x.γ) :=
  (A.prepend x k).oriented_weight _ _ _ hm hy

variable (A M x u v a c) (z : ℝ)
theorem marked_finish (p : M.Bundle) :
    M.component 0 ((A.prepend x (Fin.last n)).up M (frontWeight v c) z p) =
      ((z:ℂ)-c) • M.component 0 p := by
  rw [up_apply,front_zero,Fin.sum_univ_succ]
  simp [fun i ↦ earlier_asymm (A.prepend_finish x i)]

theorem marked_sign :
    A.marked M x u v a c (Fin.last n) z = A.marked M x u v c a (Fin.last n) z := by
  let B := A.prepend x (Fin.last n)
  have hu (i : Fin n) (p : M.Bundle) :
      M.component i.succ (B.up M (frontWeight v c) z p) =
      M.component i.succ (B.up M (frontWeight v a) z p) := by
    rw [up_apply,up_apply,front_old,front_old]
  apply LinearMap.ext
  intro p
  apply M.bundle_ext
  intro i
  unfold marked oriented
  rw [Module.End.mul_apply,Module.End.mul_apply,down_apply,down_apply,Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  dsimp [B] at hu
  induction i using Fin.cases with
  | zero =>
    simp only [front_zero,marked_finish,not_earlier_self,if_false,hu]
    rw [smul_comm]
  | succ i =>
    simp only [front_old,hu,if_neg (earlier_asymm (A.prepend_finish x i))]

end Order
end Upq.Angular
