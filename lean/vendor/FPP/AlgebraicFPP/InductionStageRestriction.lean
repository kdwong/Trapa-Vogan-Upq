import AlgebraicFPP.InductionStageCompact
import ClassicalFPP.DerivedEnvelopingEvaluation

/-! Restriction of an induction stage to the full compact tangent pair. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalInduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
  [FiniteDimensional ℂ g] (Q : InductionStage P B)

local notation "hC" => R.separates
local notation "hB" => Q.ambientPresentation.separates
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "r" => Q.compact

/-- The full compact Lie algebra, with the smaller compact group
obtained by restriction from the induction data. -/
abbrev restrictedCompactPair : GKCoordinates B P.tangentImage :=
  SectionFour.coordinateRestrictedPair (K) Q.compact.coordinate

instance restrictedCompactPresentation : Q.restrictedCompactPair.Presentation :=
  P.restrictedTangentPresentation R.separates R.conjugate_inclusion Q.compact

/-- Compact restriction at the Lie algebra of the larger compact group. -/
abbrev compactLieRestriction : GKCoordinates.CompactRestriction (K) Q.restrictedCompactPair :=
  SectionFour.coordinatePairRestriction (K) Q.compact.coordinate

/-- Forgetting the noncompact Lie directions at the larger group. -/
abbrev _root_.ClassicalFPP.GKCoordinates.compactRestrictionFunctor
    (G : GKCoordinates A g) [V : G.Presentation] :
    Representations.{0} G ⥤
      Representations.{0} (G.tangentImagePair V.separates V.conjugate_inclusion) :=
  restrictLieFunctor G.tangentImage.incl
    (G.tangentImagePair_inclusion V.separates V.conjugate_inclusion)
    (G.tangentImagePair_adjoint V.separates V.conjugate_inclusion)

/-- Forgetting the same Lie directions at the inducing compact group. -/
abbrev restrictAmbientToCompact :
    Representations.{0} Q.ambientPair ⥤ Representations.{0} Q.restrictedCompactPair :=
  restrictLieFunctor P.tangentImage.incl
    (P.tangentImagePair_restrict_inclusion hC R.conjugate_inclusion Q.compact)
    (P.tangentImagePair_restrict_adjoint hC R.conjugate_inclusion Q.compact)

/-- Restriction of the Lie action commutes with derived change of
the compact group, with the center included in the ambient action. -/
def derivedCompactIso (n : ℕ) :
    Q.derived n ⋙ P.compactRestrictionFunctor ≅
      Q.restrictAmbientToCompact ⋙
        zuckermanDerived (P.tangentImagePresentation R.separates R.conjugate_inclusion).preservesBracket
          Q.restrictedCompactPresentation.preservesBracket
          Q.compact.coordinate.toCoalgHom.toLinearMap n :=
  zuckermanDerivedLieRestrictionIso P.tangentImage Q.compact Q.compactLieRestriction rfl
    hB R.preservesBracket Q.ambientPresentation.preservesBracket
    (P.tangentImagePair_adjoint hC R.conjugate_inclusion)
    (P.tangentImagePair_restrict_adjoint hC R.conjugate_inclusion Q.compact)
    (P.tangentImagePair_inclusion hC R.conjugate_inclusion)
    (P.tangentImagePair_restrict_inclusion hC R.conjugate_inclusion Q.compact)
    R.adjoint_differential Q.ambientPresentation.adjoint_differential
    (P.tangentImagePresentation R.separates R.conjugate_inclusion).preservesBracket Q.restrictedCompactPresentation.preservesBracket n

end InductionStage

end ClassicalFPP
