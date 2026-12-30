import ClassicalFPP.RelativeProjectionData

/-! The action and the compact coefficients of the normalized inflation. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.RelativeNormalizedInductionData
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L) (Z : Representations.{0} L)

theorem normalized_action_trace (x : N.parabolic) (v : Z.V) :
    (N.normalizedInflationFunctor.obj Z).action x v =
      Z.action (N.projection x) v + LinearMap.trace ℂ N.radical.V (N.radical.action x) • v := by
  let U := inflate N.projection N.projection_inclusion N.projection_adjoint Z
  change (show Z.V from (pairCharacterTwist N.determinant U).action x v) = _
  rw [pairCharacterTwist_action]
  change Z.action (N.projection x) v + (pairDeterminantCharacter N.radical 1).differential x • v = _
  rw [pairDeterminantCharacter_one_apply]

theorem normalized_coact_det :
    (N.normalizedInflationFunctor.obj Z).coact =
      (shift Z.V (N.determinant.value : B)).comp Z.coact := by
  let U := inflate N.projection N.projection_inclusion N.projection_adjoint Z
  have he : U.coact = Z.coact :=
    inflate_coact N.projection N.projection_inclusion N.projection_adjoint Z
  exact (pairCharacterTwist_coact N.determinant U).trans
    (congrArg (fun a : Z.V →ₗ[ℂ] Z.V ⊗[ℂ] B ↦
      (shift Z.V (N.determinant.value : B)).comp a) he)

end SectionFour.RelativeNormalizedInductionData

end ClassicalFPP
