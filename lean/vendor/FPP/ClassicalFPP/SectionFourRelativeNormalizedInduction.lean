import ClassicalFPP.LieRestrictionCoinduction
import ClassicalFPP.SectionFourPairDeterminantCharacter
import ClassicalFPP.ZuckermanDerived
import Mathlib.CategoryTheory.Adjunction.Additive

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

/-- Structural data for normalized induction inside a reductive algebraic
pair. The finite module is the actual adjoint representation on the kernel
of the parabolic projection. No assertion about an inducing constituent
or its infinitesimal character is included. -/
structure RelativeNormalizedInductionData (P : GKCoordinates A g) [P.Presentation]
    (L : GKCoordinates B l) [L.Presentation] where
  parabolic : LieSubalgebra ℂ g
  ambientPair : GKCoordinates B g
  [ambientPresentation : ambientPair.Presentation]
  compact : GKCoordinates.CompactRestriction P ambientPair
  parabolicPair : GKCoordinates B parabolic
  [parabolicPresentation : parabolicPair.Presentation]
  parabolic_inclusion : parabolic.incl.comp parabolicPair.inclusion = ambientPair.inclusion
  parabolic_adjoint : (parabolic.incl.toLinearMap.rTensor B).comp
    parabolicPair.adjoint.coact = ambientPair.adjoint.coact.comp parabolic.incl.toLinearMap
  projection : parabolic →ₗ⁅ℂ⁆ l
  projection_inclusion : projection.comp parabolicPair.inclusion = L.inclusion
  projection_adjoint : (projection.toLinearMap.rTensor B).comp parabolicPair.adjoint.coact =
    L.adjoint.coact.comp projection.toLinearMap
  radical : Representations.{u} parabolicPair
  radical_finite : FiniteDimensional ℂ radical.V
  radicalEmbedding : radical.V →ₗ[ℂ] g
  radical_injective : Function.Injective radicalEmbedding
  radical_range : LinearMap.range radicalEmbedding =
    projection.ker.toSubmodule.map parabolic.incl.toLinearMap
  radical_adjoint : (radicalEmbedding.rTensor B).comp radical.coact =
    ambientPair.adjoint.coact.comp radicalEmbedding
  radical_action : ∀ x v, radicalEmbedding (radical.action x v) =
    ⁅(x : g), radicalEmbedding v⁆
  ambient_bracket : EnvelopingCoaction.PreservesBracket ambientPair.adjoint

namespace RelativeNormalizedInductionData

variable {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

attribute [instance] ambientPresentation parabolicPresentation radical_finite

/-- The determinant character of the actual relative nilradical. -/
def determinant : PairCharacter N.parabolicPair := pairDeterminantCharacter N.radical 1

/-- The relative middle degree is the dimension of the compact part of
the actual nilradical. -/
def degree : ℕ := Module.finrank ℂ
  ↥(LinearMap.range N.radicalEmbedding ⊓ LinearMap.range P.inclusion.toLinearMap)

private def twistFunctor : Representations.{u} N.parabolicPair ⥤ Representations.{u} N.parabolicPair where
  obj := pairCharacterTwist N.determinant
  map {X Y} f := Representations.ofMap (Representations.linearMap (X := X) (Y := Y) f)
    ((pairCharacterTwist_intertwines_iff N.determinant _ _ _).mpr
      (Representations.morphism_intertwines f))
  map_id _ := Representations.hom_ext rfl
  map_comp _ _ := Representations.hom_ext rfl

private instance : N.twistFunctor.Additive where
  map_add := by intros; apply Representations.hom_ext; rfl

/-- Inflation followed by the actual nilradical determinant twist. -/
def normalizedInflationFunctor : Representations.{u} L ⥤ Representations.{u} N.parabolicPair :=
  Representations.restrictLieFunctor N.projection N.projection_inclusion N.projection_adjoint ⋙
    N.twistFunctor

instance : N.normalizedInflationFunctor.Additive := inferInstanceAs
  (Representations.restrictLieFunctor N.projection N.projection_inclusion N.projection_adjoint ⋙
    N.twistFunctor).Additive

/-- Actual normalized algebraic coinduction, before the Zuckerman functor. -/
def normalizedCoinductionFunctor : Representations.{u} L ⥤ Representations.{u} N.ambientPair :=
  N.normalizedInflationFunctor ⋙ RationalCoinduction.lieCoinductionFunctor
    N.parabolic N.ambientPair N.parabolicPair N.ambient_bracket
      N.parabolic_adjoint N.parabolic_inclusion

instance : N.normalizedCoinductionFunctor.Additive := by
  letI := (RationalCoinduction.lieCoinductionAdjunction N.parabolic N.ambientPair
    N.parabolicPair N.ambient_bracket N.parabolic_adjoint N.parabolic_inclusion).right_adjoint_additive
  unfold normalizedCoinductionFunctor
  infer_instance

/-- Relative normalized right cohomological induction in the stated degree,
defined by the original algebraic coinduction and derived Zuckerman functors. -/
def rightInductionFunctor (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (n : ℕ) :
    Representations.{u} L ⥤ Representations.{u} P :=
  N.normalizedCoinductionFunctor ⋙ Representations.zuckermanDerived hP N.ambient_bracket
    N.compact.coordinate.toCoalgHom.toLinearMap n

end RelativeNormalizedInductionData

end ClassicalFPP.SectionFour
