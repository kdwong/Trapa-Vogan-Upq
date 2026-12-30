import SharedGK.Modules.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section

open Polynomial
open scoped InnerProductSpace

namespace ClassicalFPP

/-- The quadratic coefficient in the negativity computation of Theorem 3.12.
The affine direction is symmetric and the compact projection is orthogonal. -/
theorem deformation_diagonal_polynomial {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (D M P : Module.End ℂ V) (u : V)
    (hM : ∀ x y, ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ)
    (hP : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hPP : ∀ x, P (P x) = P x) (hne : P (M u) ≠ 0) :
    ∃ p : ℝ[X], p.degree = 2 ∧ p.leadingCoeff = -(‖P (M u)‖ ^ 2) ∧
      ∀ t : ℝ, p.eval t = -(⟪u, (D + (t : ℂ) • M) (P ((D + (t : ℂ) • M) u))⟫_ℂ).re := by
  have hc : (⟪u, M (P (M u))⟫_ℂ).re = ‖P (M u)‖ ^ 2 := by
    rw [← hM]
    have he := hP (M u) (P (M u))
    rw [hPP] at he
    rw [← he]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  let a : ℝ := -(‖P (M u)‖ ^ 2)
  let b : ℝ := -(⟪u, D (P (M u))⟫_ℂ).re - (⟪u, M (P (D u))⟫_ℂ).re
  let c : ℝ := -(⟪u, D (P (D u))⟫_ℂ).re
  have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  refine ⟨C a * X ^ 2 + C b * X + C c, degree_quadratic ha, leadingCoeff_quadratic ha, ?_⟩
  intro t
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul, hc, a, b, c]
  ring

end ClassicalFPP
