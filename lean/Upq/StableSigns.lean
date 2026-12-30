import Upq.OscillatorLimit

/-! # A common pair of ranks for the first tests and one negative square -/

noncomputable section
open Filter
namespace Upq.ThetaFamily

variable {D : Datum} {a b : ℤ} (U : ThetaFamily D a b)
variable {S : Finset (Index D.p D.q)} {μ : D.Weight} {Q : Shape D.p D.q}

theorem eventually_positive (hp : Sesqui.Positive (D.limitForm a b Q)) :
    ∀ᶠ n : ℕ in atTop, Sesqui.Positive ((U.stage n).pull (U.form n) Q) := by
  filter_upwards [(U.convergence Q).positive hp] with n hn
  intro x hx
  have he := hn x hx
  rw [U.normalized_apply] at he
  exact (div_pos_iff_of_pos_right (U.normalizer_pos n)).mp he

theorem eventually_negative (hn : Sesqui.NegativeSquare (D.limitForm a b Q)) :
    ∀ᶠ n : ℕ in atTop, Sesqui.NegativeSquare ((U.stage n).pull (U.form n) Q) := by
  filter_upwards [(U.convergence Q).negative hn] with n h
  obtain ⟨x,hx⟩ := h
  rw [U.normalized_apply] at hx
  rw [div_lt_iff₀ (U.normalizer_pos n), zero_mul] at hx
  exact ⟨x,hx⟩

theorem eventually_signs (hc : D.Cut S) (hsep : Separates D.τ.val S a b) (bad : D.Bad μ) :
    ∀ᶠ n : ℕ in atTop, (U.stage n).Signs (U.form n) μ := by
  have ht := U.eventually_positive (D.initial_positive hc hsep)
  have hn := U.eventually_negative (D.source_negative a b bad.2)
  have hf : ∀ᶠ n : ℕ in atTop, ∀ Q ∈ (Shape.ofWeight a b D.τ).neighbors,
      Sesqui.Positive ((U.stage n).pull (U.form n) Q) :=
    (Shape.finite_neighbors _).eventually_all.mpr fun Q hQ ↦
      U.eventually_positive (D.neighbor_positive hc hsep bad.1 hQ)
  filter_upwards [ht,hf,hn] with _ h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

include U in
theorem transport (hc : D.Cut S) (hsep : Separates D.τ.val S a b) (bad : D.Bad μ) :
    D.Transport μ a b := by
  obtain ⟨n,hsign,hn⟩ :=
    ((U.eventually_signs hc hsep bad).and (eventually_ge_atTop (3*(D.p+D.q)))).exists
  apply (U.stage n).transport (U.form n) (U.spectrum n) (U.correspondence n) hc hsep
    (by omega) (by omega) _ hsign
  have := U.balance
  omega

end Upq.ThetaFamily
