import Upq.NormalizedFlag
import Upq.InducingList
import Upq.SimpleQuotient

/-! # The external classification and the standard quotient

The angular and continuous parameters are specified before a compact
type is tested. There is no intertwining operator or signature in any
of the classification statements. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule CategoryTheory
namespace Upq
open Angular
variable {p n d : ℕ}

namespace Datum
variable (D : Datum)

/-- In Method II the split exponents are indexed by the paired axes.
Only the occurrence of the two indicated coordinates is needed for
the lattice calculation, even in the presence of repeated coordinates. -/
structure Parameters (γ : Angular.Weight D.q) (ν : Fin D.q → ℝ) : Prop where
  radial : ∀ i, 0 ≤ ν i
  endpoints : ∃ Λ : Fin (D.p + D.q) → ℝ, D.G.coords.HasMatrixInfinitesimalCharacter D.X Λ ∧
    ShiftedIntegral Λ ∧ (∀ i, ∃ j, Λ j = (γ i : ℝ)/2 + ν i) ∧
    (∀ i, ∃ j, Λ j = (γ i : ℝ)/2 - ν i)
  constituent : ∀ (w : Fin D.q → ℝ), characters γ w = characters γ ν →
    ∀ (σ : Equiv.Perm (Fin D.q)), Antitone (w ∘ σ) →
    ∀ (T : Representations.{0} D.G.pair), D.G.Flag T γ w σ →
    ∀ Z : D.G.SimpleQuotient T, D.G.Occurs Z.Y D.τ → Nonempty (Z.Y ≅ D.X)

end Datum

namespace External

/-- Normalized induction from a complete isotropic flag, in its algebraic
compact picture. The matrices in Axes.Differential are the differential
of the inducing character times the square root of the modulus. -/
axiom flag (G : UnitaryPair p n) (hp : n ≤ p) (γ : Angular.Weight n) (ν : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ∃ T : Representations.{0} G.pair, Nonempty (G.Flag T γ ν σ)

/-- Wong–Zhang, IMRN 2024, Theorem 2.3, §2.1, Methods I and II.
The datum has only rectangles and trapezoids, hence zero parallelograms.
The number of tempered constituents is 2^0. -/
axiom temperedBlocks (G : UnitaryPair p n) {γ : Angular.Weight n} {δ : Angular.Weight d}
    (B : UpperBlocks p γ δ) (hr : B.residual = 0) (τ : Dominant p n)
    (hu : τ.val.top = B.top) (hl : τ.val.bottom = B.bottom)
    (T : Representations.{0} G.pair) (σ : Equiv.Perm (Fin n)) (h : G.Flag T γ 0 σ) :
    T.IsIrreducible ∧ G.Lowest T τ

/-- Wong–Zhang, §2.2, Definition 2.5 and Method II, with the infinitesimal
character of normalized induction. The residual compact representation
here has highest weight zero. The assertion concerning a quotient is
uniqueness of the irreducible factor containing the prescribed type. -/
axiom upperParameters (D : Datum) {γ : Angular.Weight D.q} {δ : Angular.Weight d}
    (B : UpperBlocks D.p γ δ) (hr : B.residual = 0)
    (hu : D.τ.val.top = B.top) (hl : D.τ.val.bottom = B.bottom) :
    ∃ ν, D.Parameters γ ν

/-- Lowest-type survival for the zero-residual block data of §2 of
Wong–Zhang. Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1 and Proposition
6.6, concern standard modules with the required parameters. Identifying
the ordered abstract flag with the appropriate standard module, also on
the walls of the chamber, is part of the assumption. -/
axiom blockLowestInQuotient (G : UnitaryPair p n) {γ : Angular.Weight n} {ν : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (hν : ∀ i, 0 ≤ ν i) (ha : Antitone (ν ∘ σ))
    (T₀ T : Representations.{0} G.pair) (h₀ : G.Flag T₀ γ 0 σ) (ht : G.Flag T γ ν σ)
    (hi : T₀.IsIrreducible) (τ : Dominant p n) (hl : G.Lowest T₀ τ)
    {δ : Angular.Weight d} (B : UpperBlocks p γ δ) (hr : B.residual = 0)
    (hu : τ.val.top = B.top) (hb : τ.val.bottom = B.bottom) :
    ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y τ

end External
end Upq
