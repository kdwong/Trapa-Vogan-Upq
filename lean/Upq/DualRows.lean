import Upq.DualTriangles
import Upq.FrontBlocks

/-! # The two off-diagonal maps of the dual polynomial -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (M)

def raiseFromTail : (M.omitAt 0).Bundle →ₗ[ℂ] M.V :=
  ∑ i, M.E 0 i.succ ∘ₗ (M.omitAt 0).component i

def lowerIntoTail : M.V →ₗ[ℂ] (M.omitAt 0).Bundle :=
  (M.omitAt 0).assemble fun i ↦ M.E i.succ 0

theorem raiseFromTail_apply (q : (M.omitAt 0).Bundle) :
    M.raiseFromTail q = ∑ i, M.E 0 i.succ ((M.omitAt 0).component i q) := by
  rw [raiseFromTail,LinearMap.sum_apply]
  rfl

theorem lowerIntoTail_apply (p : M.V) (i : Fin n) :
    (M.omitAt 0).component i (M.lowerIntoTail p) = M.E i.succ 0 p := rfl

end Space
namespace Order
variable (A M x) (z : ℝ) (y : M.Bundle)

theorem coUp_zero :
    M.component 0 ((A.prepend x 0).coUp M (A.prepend x 0).upperEnd z y) =
    ((z:ℂ)+x.u) • M.component 0 y + M.raiseFromTail (M.remainder 0 y) := by
  rw [coUp_apply,Fin.sum_univ_succ,M.raiseFromTail_apply]
  simp only [upperEnd,prepend_zero,not_earlier_self,if_false,zero_add,A.prepend_start x,if_true,
    M.remainder_apply,Fin.zero_succAbove]

theorem coDown_zero :
    M.component 0 ((A.prepend x 0).coDown M (A.prepend x 0).lowerEnd z y) =
      ((z:ℂ)+x.v) • M.component 0 y := by
  rw [coDown_apply,Fin.sum_univ_succ]
  simp [lowerEnd,fun i ↦ earlier_asymm (A.prepend_start x i)]

theorem coUp_rest :
    M.remainder 0 ((A.prepend x 0).coUp M (A.prepend x 0).upperEnd z y) =
    A.coUp (M.omitAt 0) A.upperEnd z (M.remainder 0 y) := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [M.remainder_apply,Fin.zero_succAbove,coUp_apply,Fin.sum_univ_succ,coUp_apply,
    if_neg (earlier_asymm (A.prepend_start x i)),zero_add]
  simp only [upperEnd,prepend_old,prepend_earlier,M.remainder_apply,Fin.zero_succAbove]

theorem coDown_rest :
    M.remainder 0 ((A.prepend x 0).coDown M (A.prepend x 0).lowerEnd z y) =
    M.lowerIntoTail (M.component 0 y) + A.coDown (M.omitAt 0) A.lowerEnd z (M.remainder 0 y) := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [M.remainder_apply,Fin.zero_succAbove,coDown_apply,Fin.sum_univ_succ,map_add,
    coDown_apply,if_pos (A.prepend_start x i),M.lowerIntoTail_apply,add_left_comm]
  simp only [lowerEnd,prepend_old,prepend_earlier,M.remainder_apply,Fin.zero_succAbove]

theorem dual_blocks :
    let s := ((z:ℂ)+x.u) • M.component 0 y + M.raiseFromTail (M.remainder 0 y)
    M.component 0 ((A.prepend x 0).Q M z y) = ((z:ℂ)+x.v) • s ∧
    M.remainder 0 ((A.prepend x 0).Q M z y) =
      M.lowerIntoTail s + A.Q (M.omitAt 0) z (M.remainder 0 y) := by
  simp only [Q,coOriented,Module.End.mul_apply,coUp_zero,coDown_zero,coDown_rest,coUp_rest,and_self]

end Order
end Upq.Angular
