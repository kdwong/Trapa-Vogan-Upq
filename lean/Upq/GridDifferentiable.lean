import Upq.CartanDifferentiable
import Upq.GridUniqueness

/-! # Differentiability of polynomial oscillator coefficients -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable {γ : ℝ → RealGroup p q} {M : LieMatrix p q} {t : ℝ}

theorem diff_moment (h : Tangent γ M t) (k : Both p q →₀ ℕ) :
    DifferentiableAt ℝ (fun z ↦ Gaussian.moment (kernel (γ z)) k) t := by
  induction k using WellFounded.induction (measure Finsupp.degree).wf with
  | h k ih =>
    by_cases hz : k = 0
    · simp only [hz,Gaussian.start]; exact differentiableAt_const _
    obtain ⟨i,hi⟩ := Gaussian.positive_index hz
    let m := k - Finsupp.single i 1
    have hd : m.degree + 1 = k.degree := Gaussian.drop_degree k i hi
    have hk : m + Finsupp.single i 1 = k := Gaussian.reduce k i hi
    simp_rw [← hk,Gaussian.recurrence _ (kernel_symm _)]
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    by_cases hj : m j = 0
    · simp only [hj,Nat.cast_zero,mul_zero,zero_mul]; exact differentiableAt_const _
    have hd' := Gaussian.drop_degree m j hj
    exact ((h.diff_kernel i j).mul_const _).mul
      (ih (m - Finsupp.single j 1) (show (m - Finsupp.single j 1).degree < k.degree by omega))

theorem diff_form (hd : (r:ℤ)-s = a-b) (h : Tangent γ M t) (u v : Poly p q r s) :
    DifferentiableAt ℝ (fun z ↦ form a b (γ z) u v) t := by
  simp_rw [eval_form hd]
  simp only [product]
  refine DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun n _ ↦
    DifferentiableAt.const_mul ((h.correction hd).differentiableAt.mul ?_) _
  refine DifferentiableAt.fun_finsetProd fun j _ ↦ ?_
  simp only [factor,value]
  by_cases e : sign j = 1
  · simp only [if_pos e]; exact diff_moment h _
  · simp only [if_neg e]; exact (diff_moment h _).star

end Upq.Oscillator.Grid
end
