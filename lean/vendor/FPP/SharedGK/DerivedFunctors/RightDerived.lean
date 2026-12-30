import SharedGK.Modules.Basic
import SharedGK.Normalization.Opposed
import SharedGK.CompactFunctors.CompactRestriction

/-! Normalized cohomological induction for algebraic Harish–Chandra pairs. -/

noncomputable section

open Langlands.HarishChandra
open CategoryTheory

namespace Langlands.RealCoveringGroups.HarishChandraPair

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {U V W : LieSubalgebra ℂ g} {h : J.Stable U} {l : J.Stable V} {w : J.Stable W}

namespace CompactMap

variable (r : J.CompactMap H)

/-- Rational Lie coinduction followed by the right derived Zuckerman functor. -/
def rightCohomologicalInduction (p : h.Projection l) (n : ℕ) :
    GK.{0} l.pair ⥤ GK.{0} H :=
  p.normalizedCoinduction ⋙ r.rightZuckerman n

end CompactMap
end Langlands.RealCoveringGroups.HarishChandraPair
