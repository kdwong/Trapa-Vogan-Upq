import SharedGK.Modules.Basic
import SharedGK.Normalization.Projection

/-! The two normalized functors before passing to the larger group. -/

noncomputable section

open CategoryTheory Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.HarishChandraPair

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {U V W : LieSubalgebra ℂ g} {h : J.Stable U} {l : J.Stable V} {w : J.Stable W}

/-- Two equivariant projections onto the same Levi algebra, with complementary
radicals in the ambient vector space. -/
structure Opposed (p : h.Projection l) (q : w.Projection l) : Prop where
  intersection : U ⊓ W = V
  sum : U.toSubmodule ⊔ W.toSubmodule = ⊤

namespace Stable.Projection

variable (p : h.Projection l)

/-- Tensor by the determinant of the kernel, then inflate. -/
abbrev normalizedInflation : GK.{0} l.pair ⥤ GK.{0} h.pair :=
  p.twist ⋙ p.inflate

theorem normalizedInflation_compactAction (X : GK.{0} l.pair) (k : L) (v : X.V) :
    (p.normalizedInflation.obj X).compactAction k v =
      l.pair.group.point k (ClassicalFPP.GKCoordinates.determinantCoefficient p.radical.coaction) •
        X.compactAction k v := p.twist_compactAction X k v

theorem normalizedInflation_lieAction (X : GK.{0} l.pair) (Y : U) (v : X.V) :
    (p.normalizedInflation.obj X).lieAction Y v =
      X.lieAction (p.π Y) v +
        LinearMap.trace ℂ p.radical.V (p.radical.lieAction (p.π Y)) • v :=
  p.twist_lieAction X (p.π Y) v

/-- The kernel acts trivially on the inflated module. -/
theorem normalizedInflation_radical (X : GK.{0} l.pair) (Y : U) (hY : p.π Y = 0)
    (v : X.V) : (p.normalizedInflation.obj X).lieAction Y v = 0 := by
  change (p.twist.obj X).lieAction (p.π Y) v = 0
  rw [hY, map_zero]
  rfl

abbrev normalizedCoinduction : GK.{0} l.pair ⥤ GK.{0} J :=
  p.normalizedInflation ⋙ h.coinduce

end Stable.Projection

namespace Opposed

variable {p : h.Projection l} {q : w.Projection l} (o : Opposed p q)

/-- Inflation to the opposite algebra uses the same determinant as
inflation to the original algebra. -/
abbrev oppositeInflation (_o : Opposed p q) :
    GK.{0} l.pair ⥤ GK.{0} w.pair :=
  p.twist ⋙ q.inflate

theorem oppositeInflation_lieAction (X : GK.{0} l.pair) (Y : W) (v : X.V) :
    (o.oppositeInflation.obj X).lieAction Y v =
      X.lieAction (q.π Y) v +
        LinearMap.trace ℂ p.radical.V (p.radical.lieAction (q.π Y)) • v :=
  p.twist_lieAction X (q.π Y) v

abbrev normalizedInduction : GK.{0} l.pair ⥤ GK.{0} J :=
  o.oppositeInflation ⋙ w.induce

end Opposed

end Langlands.RealCoveringGroups.HarishChandraPair
