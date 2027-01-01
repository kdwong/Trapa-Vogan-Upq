import Upq.FlagIntertwiners
import Upq.ExchangeTies
import Upq.MultiplicityPolynomial

/-! # Adjacent exchanges of normalized principal series -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T T' : Representations.{0} G.pair}
    {γ : Angular.Weight n} {ν : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}

/-- The adjacent intertwiner is normalized to have coefficient one
on the initial string. -/
theorem External.adjacentFlags (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n)
    (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : i.val+1 = j.val) (ht : ν (σ j) ≤ ν (σ i)) :
    ∃ (T T' : Representations.{0} G.pair) (F : G.Flag T γ ν σ)
      (F' : G.Flag T' γ ν (σ * Equiv.swap i j)) (J : T.V →ₗ[ℂ] T'.V) (u : ℕ → ℂ),
      (∃ C : Picture G T γ, C.ev = F.ev ∧ C.Reciprocity) ∧
      (∃ B : Picture G T' γ, B.ev = F'.ev) ∧
      (∀ a b v, J (G.units T a b v) = G.units T' a b (J v)) ∧
      PlaneCoefficients (Space.diff γ (σ i) (σ j)) (ν (σ i)-ν (σ j)) u ∧
      ∀ (L : Space n), L.Rational → ∀ (S : L.V →ₗ[ℂ] T.V), LowerMap L (G.units T) S →
        ∀ x, (∀ v, F.ev (S v) = ⟪x,v⟫_ℂ) →
        ∀ l, L.String γ (σ i) (σ j) l x → ∀ v, F'.ev (J (S v)) = u l * F.ev (S v) := by
  obtain ⟨U,a,C,P,hP⟩ := External.compactModel G hp γ
  have he : Transposition.Adjacent σ (σ * Equiv.swap i j) (σ i) (σ j) :=
    Transposition.Adjacent.swap σ i j h
  obtain ⟨φ,hφ⟩ := Transposition.adjacent (F := hP.induced ν σ)
    (H := hP.induced ν (σ * Equiv.swap i j)) rfl he ht
  refine ⟨_,_,hP.induced ν σ,hP.induced ν (σ * Equiv.swap i j),Representations.linearMap φ,_,
    ⟨P.picture _ C,rfl,hP.reciprocity _ _⟩,⟨P.picture _ C,rfl⟩,?_,
    (PlaneLimit.normalized _ (sub_nonneg.mpr ht)).coefficients,hφ⟩
  exact fun l k v ↦ (Representations.morphism_intertwines φ).1
    (G.coords.generatorUnit (finSumFinEquiv l) (finSumFinEquiv k)) v

namespace Picture
variable {C : Picture G T γ} {B : Picture G T' γ} {i j : Fin n} {t : ℝ}

/-- The equation on Lie algebra actions and the coefficient on each
compact string after normalization by the initial coefficient. -/
structure PlaneMap (C : Picture G T γ) (B : Picture G T' γ)
    (i j : Fin n) (t : ℝ) (J : T.V →ₗ[ℂ] T'.V) : Prop where
  units : ∀ a b v, J (G.units T a b v) = G.units T' a b (J v)
  scalar : ∀ (L : Space n), L.Rational → ∀ S x, C.Represents (L := L) S x →
    ∀ l, L.String γ i j l x → ∀ v,
      B.ev (J (S v)) = (Angular.scalar (Space.diff γ i j) l t : ℂ) * C.ev (S v)

end Picture
end Upq
