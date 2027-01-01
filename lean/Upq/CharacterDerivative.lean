import Upq.ComplexCharacter
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Differentiation on the split torus and the unit circle -/

noncomputable section
namespace Upq.Angular
open Complex

def splitUnit (x : ℝ) := Units.mk0 (Real.exp x : ℂ)
  (by exact_mod_cast (Real.exp_pos x).ne')

def splitDerivative (χ : ℂˣ →ₜ* ℂ) : ℂ :=
  deriv (fun x : ℝ ↦ χ (splitUnit x)) 0

def compactDerivative (χ : ℂˣ →ₜ* ℂ) : ℂ :=
  -I * deriv (fun x : ℝ ↦ χ (Circle.toUnits (Circle.exp x))) 0

theorem split_character (c : Character) (x : ℝ) :
    complexCharacter c (splitUnit x) = (Real.exp (x * (2*c.2)):ℂ) := by
  change ((Real.exp x:ℂ) / (‖(Real.exp x:ℂ)‖:ℂ)) ^ c.1 *
    ((‖(Real.exp x:ℂ)‖ ^ (2*c.2) : ℝ) : ℂ) = _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    div_self (by exact_mod_cast (Real.exp_pos x).ne'),one_zpow,one_mul,← Real.exp_mul]

theorem split_value (c : Character) :
    splitDerivative (complexCharacter c) = (2*c.2:ℝ) := by
  simp only [splitDerivative,split_character]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (2*c.2)).exp.ofReal_comp).deriv

theorem compact_value (c : Character) :
    compactDerivative (complexCharacter c) = c.1 := by
  simp only [compactDerivative,complexCharacter_circle,Circle.coe_exp,← Complex.exp_int_mul]
  have h := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).const_mul (c.1:ℂ)).cexp
  rw [h.deriv]
  simp [← mul_assoc,mul_comm]

end Upq.Angular
end
