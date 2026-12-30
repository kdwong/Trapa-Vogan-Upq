import ClassicalFPP.SectionFourRelativeNormalizedInduction
import SharedGK.Modules.Structure

/-! Relative cohomological induction with an arbitrary parabolic coefficient. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- A parabolic subpair together with the restriction to its compact group.
The input module on the parabolic already includes its normalization. -/
structure InductionStage (P : GKCoordinates A g) [P.Presentation]
    (D : Type) [CommRing D] [HopfAlgebra ℂ D] where
  parabolic : LieSubalgebra ℂ g
  ambientPair : GKCoordinates D g
  [ambientPresentation : ambientPair.Presentation]
  compact : GKCoordinates.CompactRestriction P ambientPair
  parabolicPair : GKCoordinates D parabolic
  [parabolicPresentation : parabolicPair.Presentation]
  parabolic_inclusion : parabolic.incl.comp parabolicPair.inclusion = ambientPair.inclusion
  parabolic_adjoint : (parabolic.incl.toLinearMap.rTensor D).comp
    parabolicPair.adjoint.coact = ambientPair.adjoint.coact.comp parabolic.incl.toLinearMap

attribute [instance] InductionStage.ambientPresentation InductionStage.parabolicPresentation

variable {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B h} [L.Presentation]

namespace InductionStage

variable (I : InductionStage P B)

abbrev restriction : Representations.{0} I.ambientPair ⥤ Representations.{0} I.parabolicPair :=
  restrictLieFunctor I.parabolic.incl I.parabolic_inclusion I.parabolic_adjoint

abbrev coinduction : Representations.{0} I.parabolicPair ⥤ Representations.{0} I.ambientPair :=
  RationalCoinduction.lieCoinductionFunctor I.parabolic I.ambientPair I.parabolicPair
    I.ambientPresentation.preservesBracket I.parabolic_adjoint I.parabolic_inclusion

abbrev coinductionAdjunction : I.restriction ⊣ I.coinduction :=
  RationalCoinduction.lieCoinductionAdjunction I.parabolic I.ambientPair I.parabolicPair
    I.ambientPresentation.preservesBracket I.parabolic_adjoint I.parabolic_inclusion

abbrev derived (n : ℕ) : Representations.{0} I.ambientPair ⥤ Representations.{0} P :=
  zuckermanDerived R.preservesBracket I.ambientPresentation.preservesBracket
    I.compact.coordinate.toCoalgHom.toLinearMap n

abbrev induced (n : ℕ) (U : Representations.{0} I.parabolicPair) : Representations.{0} P :=
  (I.derived n).obj (I.coinduction.obj U)

end InductionStage

namespace SectionFour.RelativeNormalizedInductionData

variable (N : RelativeNormalizedInductionData P L)

def stage : InductionStage P B where
  parabolic := N.parabolic
  ambientPair := N.ambientPair
  ambientPresentation := N.ambientPresentation
  compact := N.compact
  parabolicPair := N.parabolicPair
  parabolicPresentation := N.parabolicPresentation
  parabolic_inclusion := N.parabolic_inclusion
  parabolic_adjoint := N.parabolic_adjoint

theorem stage_induced (n : ℕ) (U : Representations.{0} L) :
    N.stage.induced n (N.normalizedInflationFunctor.obj U) =
      (N.rightInductionFunctor R.preservesBracket n).obj U := rfl

end SectionFour.RelativeNormalizedInductionData

end ClassicalFPP
