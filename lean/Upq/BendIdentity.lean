import Upq.BendCommute

/-! # The partial transpose identity on signed inducing orders -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L) (u v : Weight n) (z : ℝ) (x : L.Bundle) (k : Fin n)

theorem co_expansion :
    L.component k (A.coOriented L u v z x) =
      (((z:ℂ)+u k)*((z:ℂ)+v k)) • L.component k x +
      (∑ s with A.earlier s k, ((z:ℂ)+u s) • L.E k s (L.component s x)) +
      (∑ i with A.earlier k i, ((z:ℂ)+v k) • L.E k i (L.component i x)) +
      (∑ s with A.earlier s k, L.E k s (∑ i with A.earlier s i, L.E s i (L.component i x))) := by
  have he (s) : L.E k s (L.component s (A.coUp L u z x)) =
      ((z:ℂ)+u s) • L.E k s (L.component s x) +
      L.E k s (∑ i with A.earlier s i, L.E s i (L.component i x)) := by
    rw [coUp_apply,map_add,map_smul,← sum_filter]
  rw [coOriented,Module.End.mul_apply,coDown_apply,← sum_filter,
    sum_congr rfl (fun i _ ↦ he i),sum_add_distrib,coUp_apply,← sum_filter,
    smul_add,smul_sum,smul_smul,mul_comm]
  abel

theorem co_as_bend (hl : L.Rational) (hx : x ∈ L.contragredient.weight (u+v)) :
    A.coOriented L u v z x =
    L.bendOut (A.oriented L.contragredient.contragredient u v (1-n-z)
      (L.contragredient.cup x)) := by
  apply L.bundle_ext
  intro j
  rw [co_expansion,oriented,Module.End.mul_apply,lower_bend]
  rw [← bendUpper,sub_eq_add_neg,bend_single,bend_double,bend_correction A hl hx,
    ← A.scalar_correction,sub_smul,sub_smul,Finset.sum_smul,smul_smul]
  simp only [bendCoeff,sum_sub_distrib,sub_smul,add_smul,sum_add_distrib]
  abel

end Order
end Upq.Angular
