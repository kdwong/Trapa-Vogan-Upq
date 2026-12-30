import Upq.BendCounts

/-! # Cancellation of the scalar correction to the partial transpose -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A)

theorem later_count (i : Fin n) : (#{s | A.earlier i s}:ℂ) = n-1-A.place i := by
  have := (A.σ.symm i).isLt
  rw [card_after,Nat.cast_sub (by omega : (A.σ.symm i).val ≤ n-1),
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  rfl

theorem sum_place (k : Fin n) :
    2 * (∑ i with A.earlier i k, A.place i) = A.place k * (A.place k-1) := by
  have he := A.count_correction k (fun _ ↦ (1:ℂ))
  simp only [sum_const,← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul,mul_one,A.later_count,
    sum_sub_distrib,A.card_before] at he
  unfold place at he ⊢
  linear_combination -he

theorem scalar_correction (u v : Weight n) (z : ℝ) (k : Fin n) :
    A.bendCoeff u z k * A.bendCoeff v z k -
    (∑ s with A.earlier s k, (A.bendCoeff u z s + A.bendCoeff v z s - (↑(u s)+↑(v s)))) -
    A.place k * ((↑(u k)+↑(v k))+1) =
    ((z:ℂ)+u k) * ((z:ℂ)+v k) := by
  have he (s : Fin n) : A.bendCoeff u z s + A.bendCoeff v z s - (↑(u s)+↑(v s)) =
      2*(z:ℂ) + 2*A.place s := by unfold bendCoeff; ring
  simp only [he,sum_add_distrib,sum_const,← mul_sum,A.sum_place,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul,A.card_before]
  unfold bendCoeff place
  ring

end Order
end Upq.Angular
