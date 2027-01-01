import Mathlib.Analysis.Complex.Circle
import Upq.Translation

/-! # The characters of the real group GL(1, ℂ) -/

noncomputable section
namespace Upq.Angular

theorem power_neg_one {m : ℤ} (h : m ≠ 0) : ∃ z : Circle, (z:ℂ)^m = -1 := by
  refine ⟨Circle.exp (Real.pi / m),?_⟩
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast h
  rw [← Circle.coe_zpow,← Circle.exp_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ hn,
    Circle.coe_exp,Complex.exp_pi_mul_I]

/-- Wong–Zhang's J₁(m,2t). The first coordinate is the angular
weight, the second is half of the split exponent. -/
def complexCharacter (c : Character) : ℂˣ →ₜ* ℂ where
  toFun z := ((z:ℂ) / (‖(z:ℂ)‖:ℂ)) ^ c.1 * ((‖(z:ℂ)‖ ^ (2*c.2) : ℝ) : ℂ)
  map_one' := by simp
  map_mul' z w := by
    simp only [Units.val_mul,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Complex.ofReal_mul,mul_div_mul_comm,mul_zpow]
    ring
  continuous_toFun := by
    have he (z : ℂˣ) : ‖(z:ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.ne_zero
    have hc : Continuous (fun z : ℂˣ ↦ (z:ℂ)) := by fun_prop
    refine Continuous.mul (Continuous.zpow₀ (hc.div (Complex.continuous_ofReal.comp hc.norm)
      (fun z ↦ by simp)) _ ?_) ?_
    · exact fun z ↦ .inl (div_ne_zero z.ne_zero (by simp))
    exact Complex.continuous_ofReal.comp (hc.norm.rpow_const fun z ↦ .inl (he z))

theorem complexCharacter_circle (c : Character) (z : Circle) :
    complexCharacter c (Circle.toUnits z) = (z:ℂ)^c.1 := by
  change ((z:ℂ) / (‖(z:ℂ)‖:ℂ)) ^ c.1 * ((‖(z:ℂ)‖ ^ (2*c.2) : ℝ) : ℂ) = _
  rw [Circle.norm_coe,Real.one_rpow,Complex.ofReal_one,div_one,mul_one]

theorem complexCharacter_two (c : Character) :
    complexCharacter c (Units.mk0 (2:ℂ) (by norm_num)) = ((2 ^ (2*c.2) : ℝ):ℂ) := by
  change ((2:ℂ) / (‖(2:ℂ)‖:ℂ)) ^ c.1 * ((‖(2:ℂ)‖ ^ (2*c.2) : ℝ) : ℂ) = _
  norm_num

theorem complexCharacter_injective : Function.Injective complexCharacter := by
  intro c d h
  refine Prod.ext ?_ ?_
  · by_contra he
    obtain ⟨z,hz⟩ := power_neg_one (sub_ne_zero.mpr he)
    have hs := complexCharacter_circle c z
    rw [h,complexCharacter_circle] at hs
    rw [zpow_sub₀ (Circle.coe_ne_zero z),hs,div_self (zpow_ne_zero _ (Circle.coe_ne_zero z))] at hz
    norm_num at hz
  have hs := complexCharacter_two c
  rw [h,complexCharacter_two,Complex.ofReal_inj,Real.rpow_right_inj (by norm_num) (by norm_num)] at hs
  linarith

end Upq.Angular
end
