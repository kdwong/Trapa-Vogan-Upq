import Upq.CartanTwist

/-! # The vacuum before and after adding a pair of columns -/

noncomputable section
open ClassicalFPP
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}
open scoped ComplexOrder
variable (g : RealGroup p q)

variable {a b : ℤ} {r s : ℕ}

theorem correction_one (a b : ℤ) (r : ℕ) :
    correction (1 : RealGroup p q) a b r = 1 := by
  simp [correction,upper_one,lower_one,vacuumNorm,blocks_det]

theorem correction_norm (hd : (r:ℤ) - s = a-b) :
    ‖correction g a b r‖ = vacuumNorm g ^ (r+s) := by
  obtain ⟨z,h⟩ := lift_exists g
  rw [← h.cancel hd,norm_mul,norm_mul,h.character,norm_pow,norm_pow,RCLike.norm_conj,h.norm,
    one_mul,pow_add]

theorem correction_pair (hd : (r:ℤ) - s = a-b) :
    correction g a b (r+1) = ((vacuumNorm g:ℂ)^2) * correction g a b r := by
  obtain ⟨z,h⟩ := lift_exists g
  rw [← h.cancel hd,← h.cancel (r := r+1) (s := s+1) (a := a) (b := b) (by omega),
    ← h.norm,← Complex.mul_conj',pow_succ,pow_succ]
  ring

theorem correction_integral (hd : (r:ℤ) - s = a-b) :
    correction g a b r =
      (matrix g).det ^ (-a) * (conj (lowerDet g))⁻¹ ^ r * (lowerDet g)⁻¹ ^ s := by
  have hu : (matrix g).det ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [det_norm]; norm_num)
  have hv : conj (lowerDet g) ≠ 0 := (map_ne_zero _).mpr (lower_unit g).ne_zero
  have hw := (lower_unit g).ne_zero
  have h : ((vacuumNorm g:ℂ)^2) = (conj (lowerDet g))⁻¹ * (lowerDet g)⁻¹ := by
    have hb : 0 ≤ (modulus g)⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    rw [← mul_inv,Complex.conj_mul',vacuumNorm,← Complex.ofReal_pow,Real.sq_sqrt hb,
      blocks_det,upper_lower,norm_mul,det_norm,mul_one,RCLike.norm_conj,Complex.ofReal_inv,
      Complex.ofReal_mul,sq]
  rw [correction,h,upper_lower,mul_zpow,mul_zpow,inv_zpow,inv_zpow,← zpow_neg,
    ← zpow_neg,← zpow_natCast,← zpow_natCast,inv_zpow,inv_zpow,← zpow_neg,← zpow_neg]
  have h₁ : (conj (lowerDet g))^(-a) * (conj (lowerDet g))^(-((r:ℤ)-a)) =
      (conj (lowerDet g))^(-(r:ℤ)) := by
    rw [← zpow_add₀ hv,show -a + -((r:ℤ)-a) = -(r:ℤ) by omega]
  have h₂ : (lowerDet g)^(-b) * (lowerDet g)^(-((r:ℤ)-a)) =
      (lowerDet g)^(-(s:ℤ)) := by
    rw [← zpow_add₀ hw,show -b + -((r:ℤ)-a) = -(s:ℤ) by omega]
  rw [← h₁,← h₂]
  ring

end Upq.Cartan
end
