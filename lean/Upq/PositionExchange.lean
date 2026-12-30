import Upq.ActionInterchange
import Upq.RepresentPosition
import Upq.Realization

/-! # Equation (34) on the full compact weight space -/

noncomputable section
open ClassicalFPP LinearMap Equiv
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Space
variable {p n d : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {A : Order n} {L : Space n} {C : Picture G T A.γ}
    {S : (L.power (d+1)).V →ₗ[ℂ] T.V} {x : (L.power (d+1)).V}

namespace Angular.Order
theorem position_exchange {D : Rows} (ha : A.Presents D) (hl : L.Rational)
    {i k : Fin (d+1)} (hne : i ≠ k) (z w : ℝ) (hx : x ∈ (L.power (d+1)).weight A.γ) :
    ((z:ℂ)-w) • A.position L i z (A.position L k w x) +
      L.shuffle (swap i k) (A.position L i z (A.position L k w x)) =
    ((z:ℂ)-w) • A.position L k w (A.position L i z x) +
      A.position L k w (A.position L i z (L.shuffle (swap i k) x)) := by
  obtain ⟨F⟩ := realize ha
  obtain ⟨S,hs⟩ := F.reciprocity.lift _ (hl.power _) _ hx
  have h₁ := (hs.position F.differential hl k w).position F.differential hl i z
  have h₂ := (hs.position F.differential hl i z).position F.differential hl k w
  have h₃ := ((hs.swap_pair i k).position F.differential hl i z).position F.differential hl k w
  apply L.elementary_ext
  intro a v
  rw [inner_add_left,inner_add_left,inner_smul_left,inner_smul_left,map_sub,
    Complex.conj_ofReal,Complex.conj_ofReal,shuffle_adjoint,swap_inv,
    ← h₁.2.2,← h₁.2.2,← h₂.2.2,← h₃.2.2]
  have he := congrArg F.C.ev (L.action_interchange (F.G.matrix_units F.T) hs.1 hne z w a v)
  simpa only [map_add,map_smul,smul_eq_mul] using he

end Angular.Order
end Upq
