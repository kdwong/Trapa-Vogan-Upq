import Upq.FlagIntertwiners
import Upq.MultiplicityPolynomial

/-! # A single rank-one integral between two flag modules -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T T' : Representations.{0} G.pair}
    {γ : Angular.Weight n} {ν : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}

/-- Induction in stages and the unnormalized SL(2,ℂ) integral of Garrett,
§2. The source and target of the rank-one integral are kept separately
to allow the use of the differential of each induced action. See
External/PrincipalSeries.md for the homogeneous beta relations. -/
axiom External.adjacentFlags (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n)
    (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : i.val+1 = j.val) (ht : ν (σ j) ≤ ν (σ i)) :
    ∃ (T T' : Representations.{0} G.pair) (F : G.Flag T γ ν σ)
      (F' : G.Flag T' γ ν (σ * Equiv.swap i j)) (J : T.V →ₗ[ℂ] T'.V) (u : ℕ → ℂ),
      (∀ a b v, J (G.units T a b v) = G.units T' a b (J v)) ∧
      PlaneCoefficients (Space.diff γ (σ i) (σ j)) (ν (σ i)-ν (σ j)) u ∧
      ∀ (L : Space n), L.Rational → ∀ (S : L.V →ₗ[ℂ] T.V), LowerMap L (G.units T) S →
        ∀ x, (∀ v, F.ev (S v) = ⟪x,v⟫_ℂ) →
        ∀ l, L.String γ (σ i) (σ j) l x → ∀ v, F'.ev (J (S v)) = u l * F.ev (S v)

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
