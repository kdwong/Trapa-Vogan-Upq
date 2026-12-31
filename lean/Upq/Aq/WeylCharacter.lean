import Upq.Aq.WeylHighest

/-! # The Weyl character formula for a simple compact module -/

noncomputable section
open Upq.Angular Finset Equiv
open scoped Classical
namespace Upq.CompactCharacter
variable {n : ℕ}

variable {V : Space n} {μ : Weight n} {S : Finset (Weight n)}

theorem select_shift (h : V.Simple μ) (hs : ∀ a, degree V a ≠ 0 → a ∈ S)
    (σ : Perm (Fin n)) (c : ℂ) :
    select n (casimirValue μ) (AddMonoidAlgebra.single (shift σ) c * character V S) =
      AddMonoidAlgebra.single (μ ∘ σ + shift σ) c := by
  rw [character,series,mul_sum,map_sum,sum_eq_single_of_mem (μ ∘ σ)
    (hs _ ((permuted h σ).trans_ne one_ne_zero))]
  · rw [permuted h,AddMonoidAlgebra.single_mul_single,mul_one,add_comm,select,
      diagonal_single,if_pos (casimir_shift μ σ),mul_one]
  intro a _ ha
  by_cases hn : degree V a = 0
  · rw [hn,AddMonoidAlgebra.single_zero,mul_zero,map_zero]
  rw [AddMonoidAlgebra.single_mul_single,add_comm,select,diagonal_single,
    if_neg (mt (extreme_shift h hn σ).mp ha),mul_zero,AddMonoidAlgebra.single_zero]

/-- The character times the product over the negative roots is the
alternating sum over the Weyl group, with the integral Weyl shift. -/
theorem weyl (h : V.Simple μ) (hs : ∀ a, degree V a ≠ 0 → a ∈ S) :
    character V S * denominator n = ∑ σ : Perm (Fin n),
      AddMonoidAlgebra.single (μ ∘ σ + shift σ) ((σ.sign : ℤ) : ℂ) := by
  rw [mul_comm,← select_eigen (relations h hs).eigen,denominator_sum,sum_mul,map_sum]
  exact sum_congr rfl fun σ _ ↦ select_shift h hs σ _

end Upq.CompactCharacter
