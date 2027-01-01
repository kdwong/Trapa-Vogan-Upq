import Upq.GridForm

/-! # The Fischer form and the adjoint of a partial derivative -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

def fischer : Sesqui (Poly p q r s) := form (r:ℤ) (s:ℤ) 1

theorem fischer_mon (m n : Expo p q r s) :
    fischer (mon m) (mon n) = product (r:ℤ) (s:ℤ) 1 m n := by
  rw [fischer,form_mon,line,(Cartan.lift_exists _).choose_spec.cancel (show (r:ℤ)-s = r-s by rfl)]
  rfl

theorem factorial_product (a b : ℤ) (m : Expo p q r s) :
    product a b 1 m m = Gaussian.weight m := by
  have he (j : Index r s) : factor 1 m m j = ((∏ i, (m (i,j)).factorial : ℕ) : ℂ) := by
    unfold factor
    simp [factorial,powers]
  rw [product,Cartan.correction_one,one_mul,Gaussian.weight,Fintype.prod_prod_type,prod_comm]
  simp only [he,Nat.cast_prod]

theorem fischer_left (m : Expo p q r s) (f : Poly p q r s) :
    fischer (mon m) f = Gaussian.weight m * coeff m f := by
  conv_lhs => rw [expand f]
  rw [map_sum,sum_eq_single m]
  · rw [map_smul,smul_eq_mul,fischer_mon,factorial_product,mul_comm]
  · intro n _ hn
    rw [map_smul,fischer_mon,off_diagonal _ _ hn.symm,smul_zero]
  · intro h
    rw [notMem_support_iff.mp h,zero_smul,map_zero]

theorem fischer_right (m : Expo p q r s) (f : Poly p q r s) :
    fischer f (mon m) = Gaussian.weight m * conj (coeff m f) := by
  rw [show fischer f (mon m) = conj (fischer (mon m) f) from
    (by simpa [fischer] using (symmetry_form (show (r:ℤ)-s = r-s from rfl) 1 (mon m) f).symm),
    fischer_left,map_mul]
  simp [Gaussian.weight]

theorem adjoint_X (i : Slot p q r s) (f k : Poly p q r s) :
    fischer (X i * f) k = fischer f (pderiv i k) := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  simp only [mul_sum,mul_smul_comm,map_sum,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply]
  refine sum_congr rfl fun m _ ↦ congrArg (conj (coeff m f) • ·) ?_
  rw [show X i * mon m = mon (m + Finsupp.single i 1) by
    rw [mon,mon,X,monomial_mul,one_mul,add_comm],fischer_left,fischer_left,
    coeff_pderiv,Gaussian.weight_succ]
  ring

end Upq.Oscillator.Grid
end
