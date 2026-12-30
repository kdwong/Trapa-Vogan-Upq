import AlgebraicFPP.SpectralDivision

/-! Restriction of a matrix polynomial past one higher block. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

variable (t : ℝ[X] →ₗ[ℝ] ℝ)

private theorem realization (p : ℝ[X]) :
    ∃ q : ℝ[X], ∀ s : ℝ, q.eval s = p.eval s - t (divided s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,fun s ↦ ?_⟩
    rw [eval_add,hu,hv,eval_add,map_add,map_add]
    ring
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => exact ⟨C c,by simp⟩
    | succ n ih =>
      obtain ⟨q,hq⟩ := ih
      refine ⟨X*q - C (t (C c * X^n)),fun s ↦ ?_⟩
      rw [pow_succ',mul_left_comm (C c),eval_sub,eval_mul,eval_X,eval_C,hq]
      rw [divided_X_mul,map_add,map_smul,smul_eq_mul]
      simp only [eval_mul,eval_X]
      ring

/-- If the higher diagonal block has trace functional $t$, commuting
a matrix unit past it replaces $p$ by the polynomial defined here. -/
def reduceBy : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := (realization t p).choose
  map_add' p q := by
    apply Polynomial.funext
    intro s
    rw [eval_add,(realization t (p+q)).choose_spec,(realization t p).choose_spec,
      (realization t q).choose_spec,eval_add,map_add,map_add]
    ring
  map_smul' c p := by
    apply Polynomial.funext
    intro s
    change ((realization t (c • p)).choose).eval s = (c • (realization t p).choose).eval s
    rw [eval_smul,(realization t _).choose_spec,(realization t p).choose_spec,
      eval_smul,map_smul,map_smul]
    simp only [smul_eq_mul]
    ring

theorem eval_reduceBy (p : ℝ[X]) (s : ℝ) :
    (reduceBy t p).eval s = p.eval s - t (divided s p) :=
  (realization t p).choose_spec s

@[simp] theorem reduceBy_C (c : ℝ) : reduceBy t (C c) = C c := by
  apply Polynomial.funext
  simp [eval_reduceBy]

theorem reduceBy_X_mul (p : ℝ[X]) :
    reduceBy t (X*p) = X * reduceBy t p - C (t p) := by
  apply Polynomial.funext
  intro s
  rw [eval_reduceBy,divided_X_mul,map_add,map_smul,smul_eq_mul,eval_mul,
    eval_X,eval_sub,eval_mul,eval_X,eval_reduceBy,eval_C]
  ring

theorem reduceBy_divided (s : ℝ) (p : ℝ[X]) :
    reduceBy t (divided s p) = divided s (reduceBy t p) := by
  have h := congrArg (reduceBy t) (factor s p)
  rw [sub_mul,map_sub,reduceBy_X_mul,C_mul',map_smul,map_sub,reduceBy_C] at h
  apply mul_left_cancel₀ (X_sub_C_ne_zero s)
  rw [factor,eval_reduceBy,map_sub,sub_mul,C_mul']
  linear_combination h

end SpectralPolynomial

end ClassicalFPP
