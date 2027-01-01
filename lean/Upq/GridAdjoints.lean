import Upq.GridFischer
import Upq.GridBrackets

/-! # Adjoints of the two independent row actions -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

theorem fischer_conj (f k : Poly p q r s) : conj (fischer f k) = fischer k f := by
  simpa [fischer] using symmetry_form (show (r:ℤ)-s = r-s from rfl) 1 f k

theorem fischer_sum (f k : Poly p q r s) :
    (fischer f k).re = ∑ m ∈ f.support,
      (conj (coeff m f) * (Gaussian.weight m * coeff m k)).re := by
  conv_lhs => rw [expand f]
  simp only [map_sum,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Complex.re_sum,fischer_left]

theorem weight_re (m : Expo p q r s) (z : ℂ) :
    (conj z * (Gaussian.weight m * z)).re =
      ((∏ i, (m i).factorial : ℕ) : ℝ) * Complex.normSq z := by
  rw [mul_left_comm,mul_comm (conj z) z,Complex.mul_conj,Complex.mul_re]
  simp [Gaussian.weight,← Nat.cast_prod]

theorem fischer_nonneg (f : Poly p q r s) : 0 ≤ (fischer f f).re := by
  rw [fischer_sum]
  apply sum_nonneg
  intro m _
  rw [weight_re]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

theorem adjoint_pderiv (i : Slot p q r s) (f k : Poly p q r s) :
    fischer (pderiv i f) k = fischer f (X i * k) := by
  rw [← fischer_conj,← adjoint_X,fischer_conj]

theorem adjoint_move (i j : Slot p q r s) (f k : Poly p q r s) :
    fischer (move i j f) k = fischer f (move j i k) := by
  rw [move,move,adjoint_X,adjoint_pderiv]

theorem adjoint_first (i j : Index p q) (h : sign i = sign j)
    (t : Prop) (f k : Poly p q r s) :
    fischer (first r s t i j f) k = fischer f (first r s t j i k) := by
  rw [first,first,fields_sum,fields_sum,map_sum,map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro u _
  by_cases he : sign i = sign u ↔ t
  · rw [if_pos he,if_pos (h ▸ he)]
    exact adjoint_move _ _ f k
  · rw [if_neg he,if_neg (h ▸ he)]
    simp

end Upq.Oscillator.Grid
end
