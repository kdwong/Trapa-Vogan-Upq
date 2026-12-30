import AlgebraicFPP.BalancedExponentGap

/-! Products in the trace calculation at a boundary exponent. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

variable {x : ι → ℝ} {i : ι}

/-- No division by differences between the exponents is needed. -/
theorem Boundary.weight_identity (h : Boundary x i) :
    (2 * x i - 1) * (∏ j ∈ univ.erase i, (x i - x j)) * numerator x (1 - x i) =
    -(2 * x i * weight x i) * numerator x (x i) * delta x (1 - x i) := by
  have he :
      (∏ j ∈ univ.erase i, (x i - x j)) * (∏ j ∈ univ.erase i, (1 - x i - x j - 1)) =
        weight x i * ((∏ j ∈ univ.erase i, (x i - x j - 1)) *
          (∏ j ∈ univ.erase i, (1 - x i - x j))) := by
    unfold weight
    rw [← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    have hd : x i - x j - 1 ≠ 0 := by rcases h.gap j with h' | h' <;> linarith
    exact (div_mul_cancel₀ _ (mul_ne_zero hd
      (show 1 - x i - x j ≠ 0 by linarith [h.add j]))).symm
  have hp (s : ℝ) :
      numerator x s = (s - x i - 1) * ∏ j ∈ univ.erase i, (s - x j - 1) :=
    (mul_prod_erase univ (fun j ↦ s - x j - 1) (mem_univ i)).symm
  have hq :
      delta x (1 - x i) = (1 - x i - x i) * ∏ j ∈ univ.erase i, (1 - x i - x j) :=
    (mul_prod_erase univ (fun j ↦ 1 - x i - x j) (mem_univ i)).symm
  rw [hp,hp,hq]
  linear_combination (2 * x i - 1) * (-2 * x i) * he

end BalancedTrace

end ClassicalFPP
