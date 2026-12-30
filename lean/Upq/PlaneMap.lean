import Upq.AdjacentFlags
import Upq.ExchangeIdentity

/-! # The operator of an adjacent exchange on a compact multiplicity -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T T' : Representations.{0} G.pair}
    {γ : Angular.Weight n} {ν : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}

namespace Picture
variable {C : Picture G T γ} {B : Picture G T' γ} {i j : Fin n} {t : ℝ}
    {J : T.V →ₗ[ℂ] T'.V} {L : Space n}

theorem PlaneMap.on_string (h : PlaneMap C B i j t J)
    (hl : L.Rational) {S : L.V →ₗ[ℂ] T.V} {x : L.V} (hs : C.Represents S x)
    {l : ℕ} (hx : L.String γ i j l x) :
    B.Represents (J.comp S) (L.exchange γ i j t x) := by
  refine ⟨hs.1.comp (fun ab ↦ h.units ab.val.1 ab.val.2),hl.exchange_stable _ _ _ hx.1,?_⟩
  intro v
  rw [LinearMap.comp_apply,h.scalar L hl S x hs l hx,hs.2.2,hx.exchange,inner_smul_left,
    Complex.conj_ofReal]

theorem PlaneMap.exchange (h : PlaneMap C B i j t J)
    (hc : C.Reciprocity) (hne : i ≠ j) (hl : L.Rational)
    {S : L.V →ₗ[ℂ] T.V} {x : L.V} (hs : C.Represents S x) :
    B.Represents (J.comp S) (L.exchange γ i j t x) := by
  exact hc.exchange_of_strings hne hl (fun {_ _} hr {_} hx ↦ h.on_string hl hr hx) hs

theorem PlaneMap.quad (h : PlaneMap C B i j t J) (s : ℝ) (a b : Fin n) (v : T.V) :
    J (Upq.quad (G.units T) s a b v) = Upq.quad (G.units T') s a b (J v) := by
  rw [quad_apply,quad_apply]
  split <;> simp only [CB,Axes.D,map_add,map_sub,map_smul,map_sum,map_zero,
    LinearMap.sum_apply,Module.End.mul_apply,h.units]

theorem PlaneMap.auxiliary (h : PlaneMap C B i j t J) (z : ℝ) (S : L.Bundle →ₗ[ℂ] T.V) :
    J.comp (L.auxiliary (G.units T) z S) = L.auxiliary (G.units T') z (J.comp S) := by
  apply L.column_ext
  intro a v
  simp only [LinearMap.comp_apply,Space.auxiliary_apply,map_sum,h.quad]

end Picture
end Upq
