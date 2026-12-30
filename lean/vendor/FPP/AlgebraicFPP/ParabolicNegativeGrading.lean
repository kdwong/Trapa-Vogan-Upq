import AlgebraicFPP.ParabolicInductionStage

/-! A compact grading for rational coinduction. -/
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
namespace InductionStage

variable {P : GKCoordinates A g} [R : P.Presentation]

/-- The complement to the parabolic is a sum of negative eigenspaces
of an element of the compact Lie algebra. -/
structure NegativeGrading (I : InductionStage P B) where
  complement : Submodule ℂ g
  disjoint : IsCompl complement I.parabolic.toSubmodule
  index : Type
  [finite : Finite index]
  basis : Module.Basis index ℂ complement
  weight : index → ℂ
  grading : I.parabolic
  eigen : ∀ i, ⁅(grading : g),(basis i : g)⁆ = weight i • (basis i : g)
  negative : ∀ i, (weight i).re < 0
  tangent : AlgebraicGroupLieAlgebra ℂ B
  compact : I.ambientPair.inclusion tangent = (grading : g)

attribute [instance] NegativeGrading.finite

/-- The grading element acts by a scalar on the normalized coefficient. -/
def NegativeGrading.Scalar {I : InductionStage P B} (a : I.NegativeGrading) (U : Representations.{0} I.parabolicPair) :
    Prop := ∃ t : ℂ, ∀ v, U.action a.grading v = t • v

end InductionStage

end ClassicalFPP
