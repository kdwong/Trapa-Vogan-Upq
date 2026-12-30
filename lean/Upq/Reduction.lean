import Upq.Tangent
import Upq.Parabolic
import Upq.OscillatorResults
import Upq.StableSigns

/-! # From an arbitrary negative square to the upper fixed subspace -/

namespace Upq.Datum

/-- The simultaneous assertion of Proposition 3.1 required for
Theorem 1.1. It suffices to transport a single negative square together
with all the first tests. -/
theorem lift_negative : LiftNegative := by
  intro D μ bad S a b hc hsep
  by_cases h : D.p = 0 ∨ D.q = 0
  · have hu := (D.G.theorem11_compact h D.X D.hc D.irr D.integral D.H D.τ
      D.lowest D.mult D.norm).mpr bad.1
    obtain ⟨v,_,hv⟩ := bad.2
    have hne : v ≠ 0 := by
      rintro rfl
      simp at hv
    exact False.elim (hv.not_ge
      (D.G.normalized_positive D.X D.hc D.irr D.H D.τ D.lowest.1 D.norm hu v hne).le)
  · obtain ⟨U⟩ := ThetaFamily.exists_of_oscillator D a b (by omega) (by omega)
    exact U.transport hc hsep bad

/-- Corollary 4.3 in the form required by the proof in Section 20. -/
theorem reduce (D : Datum) (μ : D.Weight) (bad : D.Bad μ) : Reduced :=
  reduce_of_lift lift_negative D μ bad

end Upq.Datum
