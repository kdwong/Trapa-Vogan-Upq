import Upq.TraceScalar

/-! # Descent of nonnegativity on compact multiplicities -/

noncomputable section
open ClassicalFPP
namespace Upq.UnitaryPair.SimpleQuotient
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  (Y : G.SimpleQuotient T)

theorem lift_map {L : Space n} {S : L.V →ₗ[ℂ] Y.Y.V} (hs : LowerMap L (G.units Y.Y) S) :
    ∃ R : L.V →ₗ[ℂ] T.V, LowerMap L (G.units T) R ∧ Y.map.comp R = S := by
  obtain ⟨U,hu,he⟩ := G.compactSection Y.projection Y.onto
  exact ⟨U.comp S,hs.comp hu,LinearMap.ext fun v ↦ he (S v)⟩

theorem trace_pullback (H : G.Form Y.Y) {B : Sesqui T.V} {r : ℝ} (hr : 0 < r)
    (he : ∀ x y, B x y = (r : ℂ) * H.toForm (Y.map x) (Y.map y)) (L : Space n) :
    TraceNonnegative L (G.units Y.Y) H.toForm ↔ TraceNonnegative L (G.units T) B := by
  have hdiag (S : L.V →ₗ[ℂ] T.V) :
      0 ≤ (tracePair L B S S).re ↔ 0 ≤ (tracePair L H.toForm (Y.map.comp S) (Y.map.comp S)).re := by
    rw [trace_scalar he,Complex.re_ofReal_mul,mul_nonneg_iff_of_pos_left hr]
  constructor
  · exact fun h _ hs ↦ (hdiag _).mpr (h _ (hs.comp Y.intertwines))
  · intro h S hs
    obtain ⟨R,hR,rfl⟩ := Y.lift_map hs
    exact (hdiag _).mp (h R hR)

end Upq.UnitaryPair.SimpleQuotient
