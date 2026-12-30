import AlgebraicFPP.SpectralIntervalProduct

/-! Contraction of the matrix commutation relation on distinct blocks. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

namespace Block

/-- The scalar commutation formula obtained by taking the two
diagonal traces after a transition to the higher block and back. -/
structure Exchange (A B : Block) (H : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) : Prop where
  constant : ∀ c q, H (C c) q = 0
  commute : ∀ p q, H (X*p) q - H p (X*q) = B.dst p * A.src q - B.dst q * A.src p

variable {A B : Block} {H : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ}
  {s : ℝ} {f : ℝ[X]}

theorem Exchange.value (h : Exchange A B H)
    (ha : ∀ p : ℝ[X], A.src (f*p) = p.eval s * A.src f)
    (hb : B.Absent s f) (p q : ℝ[X]) :
    H p (f*q) = B.dst (divided s p) * (q.eval s * A.src f) := by
  obtain ⟨v,hv,hb⟩ := hb
  induction p using Polynomial.induction_on' generalizing q with
  | add p r hp hr =>
    rw [map_add,LinearMap.add_apply,hp,hr,map_add,map_add,add_mul]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n generalizing q with
    | zero => rw [pow_zero,mul_one,h.constant,divided_C,map_zero,zero_mul]
    | succ n ih =>
      have e := h.commute (C c * X^n) (f*q)
      rw [mul_left_comm X f,ih,eval_mul,eval_X,ha,(hb q).2.1,zero_mul,sub_zero] at e
      rw [pow_succ',mul_left_comm (C c),divided_X_mul,map_add,map_smul,smul_eq_mul]
      linear_combination e

theorem Exchange.nonneg (h : Exchange A B H)
    (ha : A.Selects s f) (hb : B.Absent s f) : 0 ≤ H f f := by
  have e := h.value ha.1 hb f 1
  rw [mul_one,eval_one,one_mul] at e
  obtain ⟨v,hv,hb⟩ := hb
  have he := (hb 1).2.2.2
  rw [mul_one] at he
  rw [e,he,mul_assoc,mul_comm (f.eval s)]
  exact mul_nonneg hv ha.2.1

theorem Exchange.zero (h : Exchange A B H)
    (ha : A.Absent s f) (hb : B.Absent s f) : H f f = 0 := by
  obtain ⟨v,hv,ha⟩ := ha
  have hz := (ha 1).1
  rw [mul_one] at hz
  have he : ∀ p : ℝ[X], A.src (f*p) = p.eval s * A.src f :=
    fun p ↦ by rw [hz,mul_zero,(ha p).1]
  have e := h.value he hb f 1
  rwa [mul_one,hz,mul_zero,mul_zero] at e

end Block

end SpectralPolynomial

end ClassicalFPP
