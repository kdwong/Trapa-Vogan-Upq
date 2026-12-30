import AlgebraicFPP.SpectralDivisionAction

/-! The action at a root of an annihilating polynomial. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem eigen_of_annihilator (M : Module.End ℝ E) {s : ℝ} {p : ℝ[X]}
    (ha : aeval M ((X - C s)*p) = 0) :
    (∀ z, M (aeval M p z) = s • aeval M p z) ∧
    (∀ z, aeval M p (M z) = s • aeval M p z) := by
  have hc : aeval M (p*(X-C s)) = 0 := by rwa [mul_comm]
  constructor
  · intro z
    have hz := DFunLike.congr_fun ha z
    rw [map_mul,map_sub,aeval_X,aeval_C,Module.End.mul_apply,LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply,
      LinearMap.zero_apply] at hz
    exact sub_eq_zero.mp hz
  · intro z
    have hz := DFunLike.congr_fun hc z
    rw [map_mul,map_sub,aeval_X,aeval_C,Module.End.mul_apply,LinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply,
      map_sub,map_smul,LinearMap.zero_apply] at hz
    exact sub_eq_zero.mp hz

theorem value_of_annihilator {ℓ : ℝ[X] →ₗ[ℝ] ℝ} {p : ℝ[X]} {s : ℝ}
    (ha : ∀ q, ℓ ((X - C s) * p * q) = 0) (q : ℝ[X]) :
    ℓ (p * q) = q.eval s * ℓ p := by
  have e : p * q = q.eval s • p + (X-C s) * p * divided s q := by
    have h := congrArg (fun r ↦ p*r) (reconstruction s q)
    rw [← C_mul']
    linear_combination -h
  rw [e,map_add,ha,add_zero,map_smul,smul_eq_mul]

theorem left_eval (s : ℝ) (p : ℝ[X]) (h : p.eval s = 0) :
    (X - C s) * divided s p = p := by rw [factor,h,map_zero,sub_zero]

end SpectralPolynomial

end ClassicalFPP
