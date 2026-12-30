import Mathlib.Data.List.TFAE
import Upq.Main
import Upq.Aq.Main
import Upq.Aq.StableMultiplicity
import Upq.EndpointTests
import Upq.FiniteFamily
import Upq.CasimirCoefficient
import Upq.ProductIntersection
import Upq.OffEndpoints
import Upq.RegularImage
import Upq.FirstEquivalence
import Upq.FirstResidue
import Upq.FusedSymmetry
import Upq.SingularRadical

/-! First signatures and unitarity for U(p,q), Theorems 1.1 and 1.3. -/

open Langlands.RealCoveringGroups
open ClassicalFPP
namespace Upq

/-- Corollary 1.4. The lowest type and the normalization enter only
through Theorem 1.1. The character presentation includes nonvanishing. -/
theorem corollary14 {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (hc : X.IsHarishChandra)
    (hirr : X.IsIrreducible)
    (hint : G.IntegralCharacter X) (H : G.Form X) (τ : Dominant p q)
    (hlow : G.Lowest X τ) (hmult : G.multiplicity X τ = 1)
    (hnorm : G.PositiveAt X H τ) :
    List.TFAE [G.FirstTests X H τ, X.IsUnitarizable G.context.conjugation,
      Aq.Presentation G X] :=
  List.tfae_cons_cons.mpr ⟨(theorem11 G X hc hirr hint H τ hlow hmult hnorm).symm,
    List.tfae_cons_cons.mpr ⟨theorem13 G X hc hirr hint, List.tfae_singleton _⟩⟩

end Upq
