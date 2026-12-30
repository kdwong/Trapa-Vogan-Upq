import Upq.Statement

/-! The objects quantified over in Theorem 1.1. -/

noncomputable section
open Langlands.RealCoveringGroups
open ClassicalFPP
namespace Upq

/-- A normalized module with its specified lowest type. -/
structure Datum where
  p : ℕ
  q : ℕ
  G : UnitaryPair p q
  X : Representations.{0} G.pair
  hc : X.IsHarishChandra
  irr : X.IsIrreducible
  integral : G.IntegralCharacter X
  H : G.Form X
  τ : Dominant p q
  lowest : G.Lowest X τ
  mult : G.multiplicity X τ = 1
  norm : G.PositiveAt X H τ

namespace Datum

variable (D : Datum)

abbrev Weight := Dominant D.p D.q

def Bad (μ : D.Weight) : Prop :=
  D.G.FirstTests D.X D.H D.τ ∧ D.G.NegativeAt D.X D.H μ

/-- A type in the invariants of the upper compact factor. -/
def UpperFixed (μ : D.Weight) : Prop := ∀ i, μ.val.top i = 0

/-- The hypotheses on the lowest type and the rank in Section 5. -/
def InRange : Prop :=
  D.UpperFixed D.τ ∧ D.q ≤ D.p ∧
    ∀ j, |D.τ.val.bottom j| ≤ (D.p : ℝ) - (D.q : ℝ)

/-- Exactly the lower compact changes in (26). -/
def CompactTests : Prop :=
  ∀ (μ : D.Weight) (i j : Fin D.q), i < j → μ.val = lower D.τ.val i j →
    D.G.NonnegativeAt D.X D.H μ

/-- The consequence of Corollary 4.3 used for a single negative square in Section 20. -/
def Reduced : Prop :=
  ∃ Z : Datum, Z.InRange ∧ ∃ ν : Z.Weight, Z.UpperFixed ν ∧
    Z.CompactTests ∧ Z.G.NegativeAt Z.X Z.H ν

theorem compactTests_of_first (tests : D.G.FirstTests D.X D.H D.τ) : D.CompactTests :=
  fun μ i j hij hμ ↦ tests μ (.inr (.inr ⟨i, j, hij, hμ⟩))

end Datum
end Upq
