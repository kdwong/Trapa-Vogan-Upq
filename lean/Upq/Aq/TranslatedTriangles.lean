import Upq.EvaluatedPolynomial
import Upq.Determinant

/-! # The triangular operators are unchanged by a determinant twist -/

noncomputable section
open LinearMap Finset
namespace Upq.Aq
open Angular
variable {q : ℕ}

/-- Tensoring by a determinant commutes with the defining tensor factor. -/
theorem define_twist (L : Space q) (r : ℤ) (i j : Fin q) (v : L.Bundle) :
    (L.twist r).defining.E i j v = (L.defining.twist r).E i j v := by
  apply L.bundle_ext
  intro k
  rw [Space.twist_apply,map_add,map_smul,L.defining_apply]
  change (L.twist r).component k ((L.twist r).defining.E i j v) = _
  rw [Space.defining_apply,Space.twist_apply]
  exact add_right_comm _ _ _

theorem triangle_twist (A : Order q) (L : Space q) (r : ℤ) (z : ℝ) (v : L.Bundle) :
    A.P (L.twist r) z v = A.P L z v := by
  have off (i : Fin q) (R : Fin q → Prop) [DecidablePred R] (h : ¬R i) :
      (∑ j, if R j then (L.twist r).E j i ∘ₗ (L.twist r).component j else 0) =
      (∑ j, if R j then L.E j i ∘ₗ L.component j else 0) := by
    apply sum_congr rfl
    intro j _
    split
    · rename_i hj
      exact LinearMap.ext fun x ↦ L.twist_off r (show j ≠ i from fun e ↦ h (e ▸ hj)) _
    · rfl
  have upper : A.above (L.twist r) = A.above L :=
    congrArg (L.assemble (W := L.Bundle)) (funext fun i ↦
      congrArg (((A.row i).v : ℂ) • L.component i + ·)
        (off i (A.earlier i) (lt_irrefl _)))
  have lower : A.below (L.twist r) = A.below L :=
    congrArg (L.assemble (W := L.Bundle)) (funext fun i ↦
      congrArg (((A.row i).u : ℂ) • L.component i + ·)
        (off i (fun j ↦ A.earlier j i) (lt_irrefl _)))
  unfold Order.P Order.T Order.U
  rw [upper,lower]

end Upq.Aq
