import Upq.OscillatorSingle
import Upq.GaussianSymmetry
import Upq.CartanContinuous

/-! # Continuity and conjugate symmetry of the normalized coefficient -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace Upq.Compact MvPolynomial Finset

namespace Grid
variable {p q : ℕ} (m n : Expo p q r s)

theorem continuous_product (hd : (r:ℤ)-s = a-b) :
    Continuous fun g : RealGroup p q ↦ product a b g m n := by
  refine (continuous_correction hd).mul (continuous_finsetProd _ fun j _ ↦ ?_)
  have h : Continuous fun g : RealGroup p q ↦ value g (powers m j) (powers n j) :=
    Gaussian.continuous_moment _ kernel_symm continuous_kernel _
  by_cases hj : sign j = 1
  · simpa only [factor,if_pos hj] using h
  · simp only [factor,if_neg hj]; exact h.star

theorem conjugate_product (hd : (r:ℤ)-s = a-b) (g : RealGroup p q) :
    conj (product a b g m n) = product a b g⁻¹ n m := by
  rw [product,product,map_mul,correction_inverse _ hd,map_prod]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  have h : conj (value g (powers m j) (powers n j)) = value g⁻¹ (powers n j) (powers m j) :=
    Gaussian.conjugate (kernel_symm g) (kernel_symm g⁻¹) _ (kernel_inverse g) (by rintro (_|_) <;> rfl)
  simp only [factor]
  split
  · exact h
  · exact congrArg conj h

end Grid
end Upq.Oscillator
end
