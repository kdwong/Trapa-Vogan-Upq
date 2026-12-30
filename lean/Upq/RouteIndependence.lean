import Upq.RouteForm
import Upq.TwistExchange

/-! # A normalized opposition product in any admissible order -/

noncomputable section
open ClassicalFPP Finset
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n p : ℕ} {A : Order n} {D : Rows} {w : List (Crossing n)}

/-- Equality of the two forms for a complete sequence of nonnegative exchanges. -/
theorem route_form (ha : A.Presents D) (h : Route A.start A.finish w)
    (hw : ∀ c ∈ w, c.i ≠ c.j ∧ 0 ≤ c.x) {L : Space n} (hl : L.Rational)
    {x y : L.V} (hx : x ∈ L.weight A.γ) (hy : y ∈ L.weight A.γ) :
    ⟪L.product A.γ w x,y⟫_ℂ = ⟪A.H L x,y⟫_ℂ := by
  obtain ⟨p,G,hp,hb⟩ := A.exists_rank
  obtain ⟨T,⟨F⟩,hs⟩ := A.flag_lowest G (show p = n+(p-n) by omega) ha.2.1 hb ha.2.2
  obtain ⟨C,_,hc,π,hf⟩ := F.picture (A := A)
  rw [H,operator_eq]
  exact hf.route_eq hc hb ha F.hc hs h hw hl hx hy

end Upq.Angular.Order
