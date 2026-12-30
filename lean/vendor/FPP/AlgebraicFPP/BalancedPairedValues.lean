import AlgebraicFPP.BalancedCoupledPolynomial
import AlgebraicFPP.SpectralDivisionAction

/-! Values of the paired polynomial and cancellation at multiple roots. -/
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

open SpectralPolynomial

theorem paired_eval (x : ι → ℝ) (s : ℝ) :
    (pairedPolynomial x).eval s = (∏ j, (s - -x j)) * ∏ j, (s-x j) := by
  simp only [pairedPolynomial,eval_mul,eval_prod,eval_sub,eval_X,eval_C]

theorem paired_value (x : ι → ℝ) (s : ℝ) :
    (pairedPolynomial x).eval s =
      (-1 : ℝ) ^ Fintype.card ι * (delta x s * numerator x (1-s)) := by
  have he : numerator x (1-s) = ∏ j, -(s - -x j) := by
    exact prod_congr rfl fun j _ ↦ by ring
  rw [paired_eval,he,prod_neg,card_univ,delta]
  have hn : ((-1 : ℝ)^Fintype.card ι)^2 = 1 := by
    rw [← pow_mul,mul_comm, pow_mul]
    norm_num
  linear_combination -((∏ j, (s-x j)) * ∏ j, (s - -x j)) * hn

theorem paired_predecessor (x : ι → ℝ) (s : ℝ) :
    (pairedPolynomial x).eval (s-1) =
      (-1 : ℝ) ^ Fintype.card ι * (numerator x s * delta x (1-s)) := by
  rw [paired_value]
  have h : delta x (s-1) = numerator x s := prod_congr rfl fun j _ ↦ by ring
  have k : numerator x (1-(s-1)) = delta x (1-s) := prod_congr rfl fun j _ ↦ by ring
  rw [h,k]

theorem paired_cancel (x : ι → ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ s, (pairedPolynomial x).eval s * f s = (pairedPolynomial x).eval s * g s) :
    f = g := by
  apply continuous_cancel univ x hf hg
  have h : (fun s ↦ (∏ j, (s-x j)) * f s) = (fun s ↦ (∏ j, (s-x j)) * g s) := by
    apply continuous_cancel univ (fun j ↦ -x j) (by fun_prop) (by fun_prop)
    intro s
    simpa only [paired_eval,mul_assoc] using he s
  exact congrFun h

end BalancedTrace

end ClassicalFPP
