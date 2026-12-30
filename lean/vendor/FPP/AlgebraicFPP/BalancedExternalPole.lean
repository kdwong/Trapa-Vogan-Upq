import AlgebraicFPP.BalancedPairedTrace
import AlgebraicFPP.SpectralReductionProducts

/-! Trace at a parameter more than one above the spectrum. -/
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

variable {x : ι → ℝ} {s a : ℝ}

structure Above (x : ι → ℝ) (s : ℝ) : Prop where
  one : 1 < s
  diff : ∀ i, 1 + x i < s
  add : ∀ i, 1 < s + x i

theorem Above.positive (h : Above x s) :
    0 < (pairedPolynomial x).eval (s-1) := by
  rw [paired_eval]
  exact mul_pos (prod_pos fun j _ ↦ by linarith [h.add j])
    (prod_pos fun j _ ↦ by linarith [h.diff j])

theorem Above.le (h : Above x s) :
    (pairedPolynomial x).eval (s-1) ≤ (pairedPolynomial x).eval s := by
  rw [paired_eval,paired_eval,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  · exact fun j _ ↦ mul_nonneg (by linarith [h.add j]) (by linarith [h.diff j])
  · exact fun j _ ↦ mul_le_mul (by linarith) (by linarith)
      (by linarith [h.diff j]) (by linarith [h.add j])

theorem Above.trace_nonneg (h : Above x s) (ha : a ≤ 1) :
    0 ≤ angularTrace x a (SpectralPolynomial.divided s (pairedPolynomial x)) := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*s-1 by linarith [h.one])
  rw [angularTrace_divided]
  exact mul_nonneg (sub_nonneg.mpr (ha.trans h.one.le)) (sub_nonneg.mpr h.le)

theorem Above.trace_ratio (h : Above x s) (ha : a ≤ 1) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ p : ℝ[X], pairedPolynomial x ∣ p →
      angularTrace x a (SpectralPolynomial.divided s p) = r * p.eval s := by
  let d := pairedPolynomial x
  have hp : 0 < d.eval s := h.positive.trans_le h.le
  refine ⟨angularTrace x a (SpectralPolynomial.divided s d) / d.eval s,
    div_nonneg (h.trace_nonneg ha) hp.le,?_⟩
  rintro _ ⟨p,rfl⟩
  rw [SpectralPolynomial.trace_divided_mul (angularTrace_mul x a),eval_mul]
  change _ = _ / d.eval s * (d.eval s * _)
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne',mul_comm]

end BalancedTrace

end ClassicalFPP
