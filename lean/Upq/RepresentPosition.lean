import Upq.ActionAt
import Upq.MultiplicityPolynomial

/-! # Compact Frobenius reciprocity for each tensor position -/

noncomputable section
open ClassicalFPP LinearMap Equiv
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Space
variable {p n d : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {A : Order n} {L : Space n} {C : Picture G T A.γ}
    {S : (L.power (d+1)).V →ₗ[ℂ] T.V} {x : (L.power (d+1)).V}

namespace Picture.Represents
variable (hs : C.Represents (L := L.power (d+1)) S x)
include hs

theorem swap_pair (i j : Fin (d+1)) :
    C.Represents (L := L.power (d+1)) (S ∘ₗ L.shuffle (swap i j)) (L.shuffle (swap i j) x) := by
  refine ⟨LowerMap.mk (fun a b v ↦ hs.1.fixed a b _) ?_,L.shuffle_weight _ hs.2.1,?_⟩
  · intro a b v
    rw [comp_apply,comp_apply,hs.1.equiv,shuffle_equiv]
  · intro v
    rw [comp_apply,hs.2.2,shuffle_adjoint,swap_inv]

theorem position {a : Axes p n} (f : a.Differential (G.units T) A.γ A.ν A.σ C.ev)
    (hl : L.Rational) (i : Fin (d+1)) (z : ℝ) :
    C.Represents (L := L.power (d+1)) (L.actionAt (G.units T) i z S) (A.position L i z x) := by
  have hu := (hs.swap_pair 0 i).polynomial (L := L.power d) f (hl.power d) z
  exact swap_pair (L := L) (d := d) hu 0 i

end Picture.Represents
end Upq
