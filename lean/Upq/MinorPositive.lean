import Upq.AdjugatePositive
import Upq.AdjugateHighest

/-! # Strict positivity of the scalar at the selected label -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable {a : ℤ}

theorem Movable.positive (h : A.Movable j a) (ha : A.Presents D)
    (hd : Antitone (A.γ - box j)) (hp : A.AdjPositive a) : 0 < A.minor a j := by
  obtain ⟨L,hl⟩ := Space.External.simple hd
  obtain ⟨w,hw,hn,hk⟩ := Opposition.highest_exists ha.2.1 hl
  have h₁ := hp L hl.rational w hw
  rw [hermitian ha hl.rational.defining (adjugate_weight hl.rational hw _) hw,
    fixes_highest ha hl.rational.defining hw hk,← inner_conj_symm,
    Complex.conj_re,adjugate_marked ha.2.1 hl hw hk h.cast] at h₁
  have h₂ : 0 < L.mass w j := lt_of_le_of_ne (inner_self_nonneg (𝕜 := ℂ))
    (mass_nonzero ha.2.1 hl hw hk hn).symm
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h₁ h₂) h.nonzero.symm

end Order
end Upq.Angular
