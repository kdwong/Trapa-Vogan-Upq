import SharedGK.Modules.Basic

/-! Divided differences in the spectral parameter. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

private theorem identity (s : ℝ) (p : ℝ[X]) :
    (X - C s) * (p /ₘ (X - C s)) = p - C (p.eval s) := by
  have e := modByMonic_add_div p (X - C s)
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  exact eq_sub_of_add_eq' e

/-- The first divided difference as a polynomial in the second argument. -/
def divided (s : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := p /ₘ (X - C s)
  map_add' p q := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero s)
    rw [mul_add,identity,identity,identity,eval_add,map_add]
    ring
  map_smul' c p := by
    change (c • p) /ₘ (X - C s) = c • _
    rw [← C_mul',← C_mul']
    apply mul_left_cancel₀ (X_sub_C_ne_zero s)
    rw [mul_left_comm (X-C s) (C c),identity,identity,eval_mul,eval_C,map_mul]
    ring

theorem factor (s : ℝ) (p : ℝ[X]) :
    (X - C s) * divided s p = p - C (p.eval s) := identity s p

theorem reconstruction (s : ℝ) (p : ℝ[X]) :
    C (p.eval s) + (X - C s) * divided s p = p := by
  rw [factor]
  ring

@[simp] theorem divided_C (s c : ℝ) : divided s (C c) = 0 := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero s)
  rw [factor,eval_C,sub_self,mul_zero]

@[simp] theorem divided_X (s : ℝ) : divided s X = 1 := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero s)
  rw [factor,eval_X,mul_one]

theorem divided_mul (s : ℝ) (p q : ℝ[X]) :
    divided s (p*q) = divided s p * q + C (p.eval s) * divided s q := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero s)
  rw [factor,mul_add,← mul_assoc,factor,mul_left_comm _ (C _),factor,eval_mul,map_mul]
  ring

theorem divided_X_mul (s : ℝ) (p : ℝ[X]) :
    divided s (X*p) = p + s • divided s p := by
  rw [divided_mul,divided_X,one_mul,eval_X,C_mul']

theorem continuous_divided (ℓ : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) :
    Continuous (fun s ↦ ℓ (divided s p)) := by
  induction p using Polynomial.induction_on' with
  | add p q h k => simp only [map_add]; exact h.add k
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => simp; exact continuous_const
    | succ n ih =>
      rw [pow_succ',mul_left_comm]
      simp only [divided_X_mul,map_add,map_smul,smul_eq_mul]
      exact continuous_const.add (continuous_id.mul ih)

end SpectralPolynomial

end ClassicalFPP
