import Upq.DualReverse

/-! # Identification of Q with the polynomial for the reflected list -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L)

theorem rev_earlier (i j : Fin n) :
    A.reflected.earlier i.rev j.rev ↔ A.earlier i j := by
  simp [earlier,reflected]

theorem rev_upper (i : Fin n) : A.reflected.upperEnd i.rev = -A.lowerEnd i := by
  simp [reflected,upperEnd,lowerEnd,Row.dual]

theorem rev_lower (i : Fin n) : A.reflected.lowerEnd i.rev = -A.upperEnd i := by
  simp [reflected,upperEnd,lowerEnd,Row.dual]

theorem dual_rev_down (z : ℝ) (x : L.Bundle) :
    A.reflected.down L.reflected A.reflected.upperEnd z (L.reverseAux x) =
    L.reverseAux (A.coDown L A.lowerEnd z x) := by
  apply L.reflected.bundle_ext
  intro j
  obtain ⟨i,rfl⟩ := Fin.rev_involutive.surjective j
  rw [down_apply,reverseAux_rev,reverseAux_rev,coDown_apply,rev_upper,Int.cast_neg,
    sub_neg_eq_add,← Equiv.sum_comp (Fin.revPerm (n := n))]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  change -(if A.reflected.earlier j.rev i.rev then _ else _) = _
  simp only [rev_earlier,Fin.rev_rev]
  split <;> simp
  rw [L.reverseAux_rev]

theorem dual_rev_up (z : ℝ) (x : L.Bundle) :
    A.reflected.up L.reflected A.reflected.lowerEnd z (L.reverseAux x) =
    L.reverseAux (A.coUp L A.upperEnd z x) := by
  apply L.reflected.bundle_ext
  intro j
  obtain ⟨i,rfl⟩ := Fin.rev_involutive.surjective j
  rw [up_apply,reverseAux_rev,reverseAux_rev,coUp_apply,rev_lower,Int.cast_neg,
    sub_neg_eq_add,← Equiv.sum_comp (Fin.revPerm (n := n))]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  change -(if A.reflected.earlier i.rev j.rev then _ else _) = _
  simp only [rev_earlier,Fin.rev_rev]
  split <;> simp
  rw [L.reverseAux_rev]

theorem reflected_P (z : ℝ) (x : L.Bundle) :
    A.reflected.P L.reflected z (L.reverseAux x) = L.reverseAux (A.Q L z x) := by
  rw [← oriented_P,oriented,Module.End.mul_apply,dual_rev_up,dual_rev_down]
  rfl

end Order
end Upq.Angular
