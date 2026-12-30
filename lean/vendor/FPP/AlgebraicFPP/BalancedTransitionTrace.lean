import AlgebraicFPP.BalancedTransitionKernel
import AlgebraicFPP.BalancedTraceWeight

/-! The two traces at an exponent separated from every lower exponent. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

variable {x v : ι → ℝ} {i : ι} {a : ℝ}

theorem Boundary.total_solution (h : Boundary x i)
    (hv : equation x a (x i) v = 1) :
    (x i - a) * total v = -1 := by
  have e := row_column x v a (x i)
  rw [hv,row_one,delta_at,zero_mul,zero_sub] at e
  apply mul_right_cancel₀ h.numerator_ne
  linear_combination e

theorem Boundary.column_total (h : Boundary x i)
    (hv : equation x a (x i) v = 1) :
    (x i - a) * delta x (1 - x i) * total (column x a (x i) v) =
      -(2 * x i - 1) * numerator x (1 - x i) := by
  have hs := h.total_solution hv
  have e := row_column x v a (1 - x i)
  rw [equation_symm,hv,row_one] at e
  have he := congrArg total (column_difference x v a (x i))
  rw [map_sub,map_smul,smul_eq_mul] at he
  linear_combination
    (x i - a) * e + (x i - a) * delta x (1 - x i) * he +
    ((1 - x i - a) * (delta x (1 - x i) - numerator x (1 - x i)) +
      delta x (1 - x i) * (2 * x i - 1)) * hs

theorem Boundary.column_row (h : Boundary x i)
    (hv : equation x a (x i) v = 1) :
    (x i - a) * row x (x i) (column x a (x i) v) =
      2 * x i * weight x i * numerator x (x i) := by
  have he : triangular x (column x a (x i) v) = x i • column x a (x i) v := by
    have e := column_equation x v a (x i)
    rw [hv,h.total_solution hv,neg_smul,one_smul,add_neg_cancel] at e
    exact (sub_eq_zero.mp e).symm
  rw [row_eigen _ _ i he]
  apply mul_right_cancel₀ h.delta_ne
  linear_combination
    (∏ j ∈ univ.erase i, (x i - x j)) * h.column_total hv - h.weight_identity

theorem Boundary.complementary_row (h : Boundary x i)
    (hv : equation x a (x i) v = 1) :
    (x i - a) * row x (x i) (column x a (1 - x i) v) = numerator x (x i) := by
  have e := congrArg (row x (x i)) (column_equation x v a (1 - x i))
  rw [equation_symm,hv,map_sub,map_add,map_smul,map_smul,row_one,
    smul_eq_mul,smul_eq_mul,delta_at] at e
  have he := row_identity x (column x a (1 - x i) v) (x i)
  rw [map_sub,map_smul,smul_eq_mul,delta_at,zero_mul] at he
  apply mul_left_cancel₀ (show 2 * x i - 1 ≠ 0 by linarith [h.half])
  linear_combination
    -(x i - a) * e + (x i - a) * he +
      (1 - x i - a) * numerator x (x i) * h.total_solution hv

end BalancedTrace

end ClassicalFPP
