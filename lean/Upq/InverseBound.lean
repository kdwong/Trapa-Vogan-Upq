import Upq.GramQuotient

/-! # A bound on a diagonal coefficient of the inverse -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {B Q : Module.End ℂ V} {c : ℝ} {w y : V}

/-- On the range of Q the inequality follows by completing a square
with the positive form B, without requiring either form to be invertible. -/
theorem inverse_bound (hc : 0 < c) (hb : B.IsPositive)
    (hq : ∀ x, (⟪B x,x⟫_ℂ).re ≤ (⟪Q x,x⟫_ℂ).re)
    (hw : B w = (c : ℂ) • w) (hy : Q y = w) :
    c * (⟪w,y⟫_ℂ).re ≤ (⟪w,w⟫_ℂ).re := by
  have h₁ := hq y
  rw [hy] at h₁
  have h₂ : 0 ≤ (⟪B ((c:ℂ) • y - w),(c:ℂ) • y - w⟫_ℂ).re := hb.2 _
  have h₃ : (⟪B y,w⟫_ℂ).re = c * (⟪w,y⟫_ℂ).re := by
    rw [hb.1,hw,inner_smul_right,Complex.re_ofReal_mul,
      ← inner_conj_symm y w,Complex.conj_re]
  rw [map_sub,map_smul,hw] at h₂
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,h₃] at h₂
  apply le_of_mul_le_mul_left _ hc
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg c)]

end Upq.Hermitian
