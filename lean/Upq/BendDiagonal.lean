import Upq.BendLower

/-! # Single sums in the partial transpose -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L) (u v : Weight n) (z : ℝ) (x : L.Bundle) (k : Fin n)

def bendUpper : L.tripleDual.V :=
  A.up L.contragredient.contragredient v (1-n-z) (L.contragredient.cup x)

theorem bendUpper_diag (s : Fin n) :
    L.entry3 s s k (A.bendUpper L v z x) = (-A.bendCoeff v z s) • L.component k x := by
  rw [bendUpper,up_cup,if_neg (A.not_earlier_self s),sub_zero,if_pos rfl]

theorem bendUpper_line (s : Fin n) :
    (-A.bendCoeff u z s) • L.entry3 s k s (A.bendUpper L v z x) =
      (if s = k then (A.bendCoeff u z k * A.bendCoeff v z k) • L.component k x else 0) +
      if A.earlier s k then A.bendCoeff u z s •
        (L.E k s (L.component s x) - L.component k x) else 0 := by
  rw [bendUpper,up_cup,if_pos rfl]
  by_cases h : s = k
  · subst s
    simp [not_earlier_self,smul_smul]
  rw [if_neg h,if_neg h,smul_zero,zero_add,zero_sub,neg_smul,smul_neg,neg_neg]
  split <;> simp

theorem bend_single :
    (∑ s, (-A.bendCoeff u z s) • L.entry3 s k s (A.bendUpper L v z x)) +
      (∑ s with A.earlier s k, L.entry3 s s k (A.bendUpper L v z x)) =
    (A.bendCoeff u z k * A.bendCoeff v z k) • L.component k x +
    ∑ s with A.earlier s k, (A.bendCoeff u z s • L.E k s (L.component s x) -
      (A.bendCoeff u z s + A.bendCoeff v z s) • L.component k x) := by
  rw [sum_congr rfl (fun s _ ↦ A.bendUpper_line L u v z x k s),sum_add_distrib,
    sum_ite_eq',if_pos (mem_univ _),← sum_filter,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [bendUpper_diag,smul_sub,add_smul,neg_smul]
  abel

end Order
end Upq.Angular
