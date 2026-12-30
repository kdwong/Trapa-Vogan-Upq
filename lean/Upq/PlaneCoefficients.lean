import Upq.ExchangeIntegral

/-! # A nonzero Laurent coefficient of the plane intertwiner -/

noncomputable section
namespace Upq.Angular

/-- The homogeneous beta integral relations, prior to normalization. -/
structure PlaneCoefficients (d : ℕ) (t : ℝ) (u : ℕ → ℂ) : Prop where
  nonzero : ∃ l, u l ≠ 0
  beta : ∀ l, u l * (rising (t+d/2+1) l : ℂ) = u 0 * (betaSum d l t : ℂ)

namespace PlaneCoefficients
variable {d : ℕ} {t : ℝ} {u : ℕ → ℂ}

theorem regular (d l : ℕ) (ht : 0 ≤ t) : ((rising (t+d/2+1) l : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rising_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) _).ne'

theorem initial (h : PlaneCoefficients d t u) (ht : 0 ≤ t) : u 0 ≠ 0 := by
  obtain ⟨l,hl⟩ := h.nonzero
  intro he
  exact (mul_ne_zero hl (regular d l ht)) (by rw [h.beta,he,zero_mul])

theorem normalize (h : PlaneCoefficients d t u) (ht : 0 ≤ t) (l : ℕ) :
    ∃ a : ℝ, a * rising (t+d/2+1) l = betaSum d l t ∧ (u 0)⁻¹ * u l = a := by
  have hr : rising (t+d/2+1) l ≠ 0 := Complex.ofReal_ne_zero.mp (regular d l ht)
  refine ⟨betaSum d l t / rising (t+d/2+1) l,div_mul_cancel₀ _ hr,?_⟩
  rw [Complex.ofReal_div,eq_div_iff (regular d l ht),mul_assoc,h.beta,
    inv_mul_cancel_left₀ (h.initial ht)]

end PlaneCoefficients
end Upq.Angular
