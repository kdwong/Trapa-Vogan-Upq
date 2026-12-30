import Upq.FromLists
import Upq.ListCriterion
import Upq.FirstContribution

/-! # Section 20. Proof of the first-signature criterion -/

noncomputable section
open Langlands.RealCoveringGroups
open ClassicalFPP
namespace Upq

/-- Theorem 18.1 on each isotypic component fixed by the upper compact factor. -/
theorem Datum.upper_fixed_positive (D : Datum) (hz : D.InRange) (ht : D.CompactTests)
    (ν : D.Weight) (hν : D.UpperFixed ν) : D.G.PositiveAt D.X D.H ν :=
  D.positive_of_nonnegative ν ((D.G.nonnegative_iff D.X D.H ν).mpr
    (D.compact_positive Angular.list_criterion hz ht ν hν))

/-- Theorem 1.1, with one specified lowest type and no regularity hypothesis. -/
theorem theorem11 {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (hc : X.IsHarishChandra)
    (hirr : X.IsIrreducible)
    (hint : G.IntegralCharacter X) (H : G.Form X) (τ : Dominant p q)
    (hlow : G.Lowest X τ) (hmult : G.multiplicity X τ = 1)
    (hnorm : G.PositiveAt X H τ) :
    X.IsUnitarizable G.context.conjugation ↔ G.FirstTests X H τ :=
  of_list_criterion Angular.list_criterion G X hc hirr hint H τ hlow hmult hnorm

theorem first_signatures {p q : ℕ} (G : UnitaryPair p q) : G.Theorem11 :=
  theorem11 G

end Upq
