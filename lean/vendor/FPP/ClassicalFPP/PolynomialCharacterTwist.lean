import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.BigOperators

noncomputable section

open Polynomial UniversalEnvelopingAlgebra

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : L →ₗ⁅ℂ⁆ ℂ)

local notation "E" => Module.End ℂ V

/-- The polynomial Lie algebra action whose specialization adds a scalar character. -/
def polynomialCharacterTwist : L →ₗ⁅ℂ⁆ E[X] where
  toLinearMap := ((CAlgHom : E →ₐ[ℂ] E[X]).toLinearMap.comp σ.toLinearMap) +
    χ.toLinearMap.smulRight X
  map_lie' := by
    intro x y
    have hχ : χ ⁅x, y⁆ = 0 := by rw [χ.map_lie, Ring.lie_def, mul_comm, sub_self]
    change C (σ ⁅x, y⁆) + χ ⁅x, y⁆ • X =
      ⁅C (σ x) + χ x • X, C (σ y) + χ y • X⁆
    simp only [hχ, zero_smul, add_zero, σ.map_lie, Ring.lie_def, map_sub, map_mul]
    let A := C (σ x)
    let B := C (σ y)
    let S := χ x • (X : E[X])
    let T := χ y • (X : E[X])
    have hcentral (z : ℂ) (p : E[X]) : (z • (X : E[X])) * p = p * (z • X) := by
      rw [smul_mul_assoc, mul_smul_comm, (commute_X p).eq]
    change A * B - B * A = (A + S) * (B + T) - (B + T) * (A + S)
    simp only [add_mul, mul_add]
    rw [show S * B = B * S from hcentral _ _, show T * A = A * T from hcentral _ _,
      show S * T = T * S from hcentral _ _]
    abel

private def evalEndomorphismPolynomial (t : ℂ) : E[X] →ₐ[ℂ] E :=
  Polynomial.eval₂AlgHom (AlgHom.id ℂ E) (algebraMap ℂ E t) (Algebra.commute_algebraMap_right t)

variable (V) in
/-- The specialization of the polynomial action at a complex scalar. -/
def characterTwistAt (t : ℂ) : L →ₗ⁅ℂ⁆ E :=
  (evalEndomorphismPolynomial t).toLieHom.comp (polynomialCharacterTwist σ χ)

theorem characterTwistAt_apply (t : ℂ) (x : L) (v : V) :
    characterTwistAt V σ χ t x v = σ x v + (t * χ x) • v := by
  let F := evalEndomorphismPolynomial (V := V) t
  change F (C (σ x) + χ x • X) v = _
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  change ((C (σ x)).eval₂ (RingHom.id E) (algebraMap ℂ E t)) v +
    χ x • (X.eval₂ (RingHom.id E) (algebraMap ℂ E t)) v = _
  rw [eval₂_C, RingHom.id_apply, eval₂_X, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, smul_smul, mul_comm (χ x) t]

private theorem eval_lift_polynomialCharacterTwist (t : ℂ) :
    (evalEndomorphismPolynomial t).comp (lift ℂ (polynomialCharacterTwist σ χ)) =
      lift ℂ (characterTwistAt V σ χ t) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change evalEndomorphismPolynomial t (lift ℂ (polynomialCharacterTwist σ χ) (ι ℂ x)) =
    lift ℂ (characterTwistAt V σ χ t) (ι ℂ x)
  rw [lift_ι_apply, lift_ι_apply]
  rfl

private def realCoefficientPolynomial (p : E[X]) (b : V →ₗ[ℂ] ℂ) (v : V) : ℝ[X] :=
  p.sum fun n A ↦ monomial n (b (A v)).re

private theorem eval_realCoefficientPolynomial (p : E[X]) (b : V →ₗ[ℂ] ℂ) (v : V) (t : ℝ) :
    (realCoefficientPolynomial p b v).eval t =
      (b (evalEndomorphismPolynomial (t : ℂ) p v)).re := by
  change (realCoefficientPolynomial p b v).eval t =
    (b (p.eval₂ (RingHom.id E) (algebraMap ℂ E (t : ℂ)) v)).re
  rw [eval₂_eq_sum]
  simp only [realCoefficientPolynomial, sum_def, eval_finsetSum, eval_monomial,
    RingHom.id_apply, LinearMap.sum_apply, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← map_pow, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, map_smul (p.coeff n), map_smul b, smul_eq_mul,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Every real matrix coefficient of the enveloping action in a scalar deformation
is a real polynomial in the deformation parameter. -/
theorem envelopingCharacterTwist_polynomial (u : UniversalEnvelopingAlgebra ℂ L)
    (b : V →ₗ[ℂ] ℂ) (v : V) :
    ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = (b (lift ℂ (characterTwistAt V σ χ (t : ℂ)) u v)).re := by
  let A := lift ℂ (polynomialCharacterTwist σ χ) u
  refine ⟨realCoefficientPolynomial A b v, fun t ↦ ?_⟩
  have h := AlgHom.congr_fun (eval_lift_polynomialCharacterTwist σ χ (t : ℂ)) u
  exact (eval_realCoefficientPolynomial A b v t).trans (congrArg (fun F : E ↦ (b (F v)).re) h)

end ClassicalFPP

