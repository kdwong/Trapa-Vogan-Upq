import Upq.BendUpper

/-! # Contracting the lower triangular factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L)

theorem sum_both_orders {V : Type} [AddCommMonoid V] (f : Fin n → Fin n → V) :
    (∑ i, ∑ s with A.earlier s i, f s i) =
    ∑ s, ∑ i with A.earlier s i, f s i := by
  simp only [sum_filter]
  exact sum_comm

theorem bent_lower_term (y : L.tripleDual.V) (s k : Fin n) :
    (∑ i with A.earlier s i, bentTerm L y i k i s) =
    (∑ i with A.earlier s i, L.E s i (L.entry3 s k i y)) -
      (#{i | A.earlier s i}:ℂ) • L.entry3 s k s y -
      if A.earlier s k then L.entry3 s s k y else 0 := by
  simp only [bentTerm,if_true,sum_sub_distrib,sum_const,Nat.cast_smul_eq_nsmul,
    sum_ite_eq',mem_filter,mem_univ,true_and]

theorem lower_bend (u : Weight n) (z : ℝ) (y : L.tripleDual.V) (k : Fin n) :
    L.component k (L.bendOut (A.down L.contragredient.contragredient u (1-n-z) y)) =
    (∑ s, (-A.bendCoeff u z s) • L.entry3 s k s y) +
      (∑ s with A.earlier s k, L.entry3 s s k y) -
      ∑ s, ∑ i with A.earlier s i, L.E s i (L.entry3 s k i y) := by
  rw [bendOut_apply,sum_congr rfl (fun i _ ↦ A.entry3_down L u (1-n-z) y i k i),
    sum_sub_distrib,A.sum_both_orders (fun s i ↦ bentTerm L y i k i s),
    sum_congr rfl (fun s _ ↦ A.bent_lower_term L y s k),sum_sub_distrib,sum_sub_distrib,
    ← sum_filter]
  have he : (∑ s, (-A.bendCoeff u z s) • L.entry3 s k s y) =
      (∑ s, (((1-n-z : ℝ):ℂ)-u s) • L.entry3 s k s y) +
      ∑ s, (#{i | A.earlier s i}:ℂ) • L.entry3 s k s y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ ↦ by rw [← add_smul,A.after_coeff]
  rw [he]
  abel

end Order
end Upq.Angular
