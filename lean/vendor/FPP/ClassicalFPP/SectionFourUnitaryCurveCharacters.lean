import SharedGK.Modules.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Derivatives of the actual integer diagonal characters along
exponential diagonal curves. -/

noncomputable section
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I J : Type*} [Fintype I] [Fintype J]

def exponentialIntegerCharacter (a : I → ℤ) (x : I → ℂ) (t : ℝ) : ℂ :=
  ∏ i, Complex.exp ((t : ℂ) * x i) ^ a i

theorem exponentialIntegerCharacter_eq (a : I → ℤ) (x : I → ℂ) (t : ℝ) :
    exponentialIntegerCharacter a x t =
      Complex.exp ((t : ℂ) * ∑ i, (a i : ℂ) * x i) := by
  unfold exponentialIntegerCharacter
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.exp_int_mul]
  congr 1
  ring

@[simp] theorem exponentialIntegerCharacter_zero (a : I → ℤ) (x : I → ℂ) :
    exponentialIntegerCharacter a x 0 = 1 := by
  simp [exponentialIntegerCharacter]

theorem hasDerivAt_exponentialIntegerCharacter (a : I → ℤ) (x : I → ℂ) :
    HasDerivAt (exponentialIntegerCharacter a x) (∑ i, (a i : ℂ) * x i) 0 := by
  let z : ℂ := ∑ i, (a i : ℂ) * x i
  have hlin := (hasDerivAt_id (0 : ℂ)).mul_const z
  have h := (Complex.hasDerivAt_exp ((0 : ℂ) * z)).comp (0 : ℂ) hlin
  have he : exponentialIntegerCharacter a x = fun t : ℝ ↦ Complex.exp ((t : ℂ) * z) :=
    funext (exponentialIntegerCharacter_eq a x)
  rw [he]
  simpa only [zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_zero,
    Function.comp_def, id_eq, z] using h.comp_ofReal

/-- Both compact rows contribute their ordinary integer weights; negative
integer exponents are retained in the group character. -/
theorem hasDerivAt_unitaryDiagonalCharacter
    (a : I → ℤ) (b : J → ℤ) (x : I → ℂ) (y : J → ℂ) :
    HasDerivAt (fun t : ℝ ↦
      (∏ i, Complex.exp ((t : ℂ) * x i) ^ a i) *
        ∏ j, Complex.exp ((t : ℂ) * y j) ^ b j)
      ((∑ i, (a i : ℂ) * x i) + ∑ j, (b j : ℂ) * y j) 0 := by
  have h := (hasDerivAt_exponentialIntegerCharacter a x).mul
    (hasDerivAt_exponentialIntegerCharacter b y)
  change HasDerivAt (fun t : ℝ ↦
    exponentialIntegerCharacter a x t * exponentialIntegerCharacter b y t)
    ((∑ i, (a i : ℂ) * x i) * exponentialIntegerCharacter b y 0 +
      exponentialIntegerCharacter a x 0 * ∑ j, (b j : ℂ) * y j) 0 at h
  simpa [exponentialIntegerCharacter] using h

end ClassicalFPP.SectionFour
