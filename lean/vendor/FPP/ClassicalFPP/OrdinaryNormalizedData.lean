import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.PairTrivialCoefficients
import ClassicalFPP.SectionFourPairDeterminantCharacter
import ClassicalFPP.InjectiveCorestriction

/-! Normalized algebraic ordinary induction with the actual modular half-density. -/

noncomputable section
open Langlands.HarishChandra ClassicalFPP.SectionFour
open CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 700000
set_option maxRecDepth 2048

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

/-- The actual relative real parabolic and its positive modular half-density.
The latter is trivial on the compact inducing group. Its differential is
half the adjoint trace on the kernel of the projection to the discrete
Levi. This kernel is the solvable real inducing radical `A N`; its split
Cartan summand contributes zero to the trace. -/
structure NormalizedData (P : GKCoordinates A g) [P.Presentation] (L : GKCoordinates B l) [L.Presentation] where
  parabolicData : RelativeNormalizedInductionData P L
  halfDensity : PairCharacter parabolicData.parabolicPair
  compact_trivial : (halfDensity.value : B) = 1
  halfTrace : ∀ x, halfDensity.differential x = (1 / 2 : ℂ) *
    LinearMap.trace ℂ parabolicData.radical.V (parabolicData.radical.action x)

namespace NormalizedData

variable {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation] (N : NormalizedData P L)

/-- Inflation of the inducing representation followed by the actual
ordinary half-density normalization. -/
def inflationFunctor : Representations.{u} L ⥤ Representations.{u} N.parabolicData.parabolicPair :=
  Representations.restrictLieFunctor N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint ⋙
      characterTwistFunctor N.halfDensity

/-- Normalized ordinary algebraic coinduction before taking compact-finite vectors. -/
def coinductionFunctor : Representations.{u} L ⥤ Representations.{u} N.parabolicData.ambientPair :=
  N.inflationFunctor ⋙ RationalCoinduction.lieCoinductionFunctor
    N.parabolicData.parabolic N.parabolicData.ambientPair N.parabolicData.parabolicPair
    N.parabolicData.ambient_bracket N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion

/-- The Harish--Chandra module of normalized ordinary parabolic induction:
normalized coinduction followed by the ordinary Zuckerman functor. -/
def functor (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    Representations.{u} L ⥤ Representations.{u} P :=
  N.coinductionFunctor ⋙ Representations.zuckermanFunctor hP
    N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

/-- Ordinary normalized induction with the specified actual inducing
character, before and after taking compact-finite vectors. -/
def parameterFunctor (χ : PairCharacter N.parabolicData.parabolicPair)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    Representations.{u} L ⥤ Representations.{u} P :=
  N.inflationFunctor ⋙ characterTwistFunctor χ ⋙ RationalCoinduction.lieCoinductionFunctor
    N.parabolicData.parabolic N.parabolicData.ambientPair N.parabolicData.parabolicPair
    N.parabolicData.ambient_bracket N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion ⋙ Representations.zuckermanFunctor hP
      N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

instance (χ : PairCharacter N.parabolicData.parabolicPair)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) : (N.parameterFunctor χ hP).Additive := by
  letI := (RationalCoinduction.lieCoinductionAdjunction N.parabolicData.parabolic
    N.parabolicData.ambientPair N.parabolicData.parabolicPair N.parabolicData.ambient_bracket
    N.parabolicData.parabolic_adjoint N.parabolicData.parabolic_inclusion).right_adjoint_additive
  unfold parameterFunctor inflationFunctor
  infer_instance

end NormalizedData

end ClassicalFPP.OrdinaryInduction
