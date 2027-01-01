import Upq.CartanKernel
import Upq.CartanCorrection
import Upq.GaussianIdentity
import Upq.GaussianBound
import Upq.GridWeights

/-! # Matrix coefficients for orthogonal sums of signed columns -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule

open MvPolynomial Finset
namespace Grid
variable {p q : ℕ}

abbrev Powers (p q : ℕ) := Index p q → ℕ

def powers (m : Expo p q r s) (j : Index r s) : Powers p q := fun i ↦ m (i,j)

def mon (m : Expo p q r s) : Poly p q r s := monomial m 1

theorem expand (f : Poly p q r s) : f = ∑ m ∈ f.support, coeff m f • mon m := by
  simpa only [mon,smul_monomial,smul_eq_mul,mul_one] using f.as_sum

/-- Taylor derivative of the normalized positive column. -/
def value (g : RealGroup p q) (m n : Powers p q) :=
  Gaussian.moment (Cartan.kernel g) (Gaussian.joined m n)

theorem orthogonal (m n : Powers p q) (h : m ≠ n) : value 1 m n = 0 :=
  Gaussian.off_diagonal (kernel_symm 1) kernel_one _ _ h

theorem factorial (m : Powers p q) : value 1 m m = ((∏ i, (m i).factorial : ℕ) : ℂ) :=
  Gaussian.diagonal (kernel_symm 1) kernel_one _

theorem vacuum (g : RealGroup p q) : value g 0 0 = 1 := by
  rw [value,Gaussian.zeros,Gaussian.start]

def factor (g : RealGroup p q) (m n : Expo p q r s) (j : Index r s) : ℂ :=
  let z := value g (powers m j) (powers n j)
  if sign j = 1 then z else conj z

def product (a b : ℤ) (g : RealGroup p q) (m n : Expo p q r s) :=
  correction g a b r * ∏ j, factor g m n j

variable (a b : ℤ)

theorem diagonal (m : Expo p q r s) : 0 < (product a b 1 m m).re := by
  have he (j : Index r s) :
      factor 1 m m j = ((∏ i, (m (i,j)).factorial : ℕ) : ℂ) := by
    unfold factor
    simp [factorial,powers]
  rw [product,correction_one,one_mul]
  simp only [he,← Nat.cast_prod,Complex.natCast_re]
  positivity

theorem off_diagonal {m n : Expo p q r s} (hm : m ≠ n) : product a b 1 m n = 0 := by
  have h : ∃ j, powers m j ≠ powers n j := by
    by_contra! he
    exact hm (Finsupp.ext fun ⟨i,j⟩ ↦ congrFun (he j) i)
  obtain ⟨j,hj⟩ := h
  rw [product,prod_eq_zero (mem_univ j) (by simp [factor,orthogonal _ _ hj]),mul_zero]

theorem estimate_product (hd : (r:ℤ)-s = a-b) (m n : Expo p q r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖product a b g m n‖ ≤ C * vacuumNorm g ^ (r+s) := by
  let B (j : Index r s) : ℝ := (Gaussian.joined (powers m j) (powers n j)).degree.factorial
  refine ⟨∏ j, B j,prod_nonneg fun j _ ↦ Nat.cast_nonneg _,?_⟩
  intro g
  rw [product,norm_mul,norm_prod,correction_norm g hd,mul_comm]
  refine mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ ↦ norm_nonneg _) ?_)
    (pow_nonneg (Real.sqrt_nonneg _) _)
  intro j _
  have h : ‖value g (powers m j) (powers n j)‖ ≤ B j :=
    Gaussian.bound _ (kernel_unitary g) (kernel_symm g) _
  simp only [factor]
  split <;> simpa using h

end Grid
open Grid
namespace Stage.Coordinates
variable {F : Stage S r s} {A : F.Actions} (C : Coordinates A a b)

/-- Bargmann's formula on an orthogonal sum. The lift can be chosen
independently at each group element and for each signature. -/
def Bargmann : Prop := ∀ g, ∃ z, Cartan.Lift g z ∧ ∀ m n,
  F.E.ω g (C.basis (mon m)) (C.basis (mon n)) =
    ((z * upperDet g) ^ (-(a+b)) * z^r * (conj z)^s) * ∏ j, factor g m n j

def Factors : Prop :=
  ∀ g m n, F.E.ω g (C.basis (mon m)) (C.basis (mon n)) = product a b g m n

theorem Bargmann.factors {C : Coordinates A a b} (H : C.Bargmann) (hd : (r:ℤ)-s = a-b) :
    C.Factors := by
  intro g m n
  obtain ⟨z,hz,h⟩ := H g
  rw [h,hz.cancel hd]
  rfl

end Stage.Coordinates
end Upq.Oscillator
end
