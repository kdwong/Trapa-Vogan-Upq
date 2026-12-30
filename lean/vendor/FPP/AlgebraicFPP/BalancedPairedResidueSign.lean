import AlgebraicFPP.BalancedPairedResidue

/-! Nonnegativity of the mixed coefficient, including coincident exponents. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]
local notation "D" => ι → ℝ
local notation "V" => (ι → ℝ) × (ι → ℝ)
open Polynomial

variable {x : ι → ℝ} {a : ℝ} {i : ι}

theorem residue_product (x : ι → ℝ) (i : ι) :
    residue x i = (∏ j, (X - C (-x j))) * ∏ j ∈ univ.erase i, (X - C (x j)) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (x i))
  rw [residue_eq,pairedPolynomial,mul_left_comm (X-C (x i)),mul_prod_erase univ (fun j ↦ X - C (x j)) (mem_univ i)]

theorem Boundary.residue_product_nonneg (h : Boundary x i) :
    0 ≤ (residue x i).eval (x i) * (-(pairedPolynomial x).eval (x i-1)) := by
  let y := x i
  have e : -(pairedPolynomial x).eval (y-1) =
      (∏ j, (y-1 - -x j)) * ∏ j ∈ univ.erase i, (y-1 - x j) := by
    rw [paired_eval,← mul_prod_erase univ (fun j ↦ y-1 - x j) (mem_univ i)]
    unfold y
    ring
  rw [residue_product,e]
  simp only [eval_mul,eval_prod,eval_sub,eval_X,eval_C]
  rw [mul_mul_mul_comm,← prod_mul_distrib,← prod_mul_distrib]
  apply mul_nonneg
  · refine prod_nonneg fun j _ ↦ mul_nonneg ?_ ?_
    · linarith [h.add j]
    · dsimp [y]; linarith [h.add j]
  refine prod_nonneg fun j _ ↦ ?_
  dsimp [y]
  rcases h.gap j with hj|hj
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

theorem Boundary.residue_trace_nonneg (h : Boundary x i) (ha : a < x i) :
    0 ≤ angularTrace x a (residue x i) * (residue x i).eval (x i) := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*x i-1 by linarith [h.half])
  rw [← mul_assoc,residue_trace,mul_assoc,mul_comm (-_)]
  exact mul_nonneg (sub_nonneg.mpr ha.le) h.residue_product_nonneg

end BalancedTrace

end ClassicalFPP
