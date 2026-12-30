import AlgebraicFPP.SpectralReduction

/-! Surjectivity of the restriction and its effect on spectral factors. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

theorem reduceBy_surjective (t : ℝ[X] →ₗ[ℝ] ℝ) : Function.Surjective (reduceBy t) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u+v,map_add _ _ _⟩
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => exact ⟨C c,by simp⟩
    | succ n ih =>
      obtain ⟨q,hq⟩ := ih
      exact ⟨X*q + C (t q), by rw [map_add,reduceBy_X_mul,reduceBy_C,
        sub_add_cancel,hq,pow_succ',mul_left_comm (C c)]⟩

variable {t : ℝ[X] →ₗ[ℝ] ℝ} {p q : ℝ[X]}

theorem trace_divided_mul (h : ∀ f, t (p*f) = 0) (s : ℝ) (f : ℝ[X]) :
    t (divided s (p*f)) = f.eval s * t (divided s p) := by
  rw [mul_comm p f,divided_mul,map_add,mul_comm _ p,h,zero_add,
    C_mul',map_smul,smul_eq_mul]

/-- The contribution of a higher block to the scalar restriction. -/
theorem reduceBy_mul (h : ∀ f, t (p*f) = 0) (f : ℝ[X]) :
    reduceBy t (p*f) = reduceBy t p * f := by
  apply Polynomial.funext
  intro s
  rw [eval_reduceBy,trace_divided_mul h,eval_mul,eval_mul,eval_reduceBy]
  ring

theorem reduceBy_reduceBy (t u : ℝ[X] →ₗ[ℝ] ℝ) :
    (reduceBy u).comp (reduceBy t) = reduceBy (t + u.comp (reduceBy t)) := by
  apply LinearMap.ext
  intro p
  apply Polynomial.funext
  intro s
  rw [LinearMap.comp_apply,eval_reduceBy,eval_reduceBy,eval_reduceBy,
    LinearMap.add_apply,LinearMap.comp_apply,reduceBy_divided]
  ring

/-- A quotient of the spectral polynomial is not needed here. Only
its two values away from the roots occur. -/
theorem reduceBy_at (h : ∀ f, t (p*f) = 0) (u : ∀ s, t (divided s p) = p.eval s - q.eval s)
    (f : ℝ[X]) (s : ℝ) :
    (reduceBy t (p*f)).eval s = q.eval s * f.eval s := by
  rw [reduceBy_mul h,eval_mul,eval_reduceBy,u,sub_sub_cancel]

end SpectralPolynomial

end ClassicalFPP
