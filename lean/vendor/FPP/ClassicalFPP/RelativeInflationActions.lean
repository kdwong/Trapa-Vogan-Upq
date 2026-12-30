import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.LieRestrictionTensor

/-! The compact and infinitesimal actions of relative normalized inflation. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ClassicalFPP.SectionFour.RelativeNormalizedInductionData
open Representations RationalComodule

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
variable {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

/-- Only the determinant character changes the compact coaction. -/
theorem normalizedInflationFunctor_coaction (Z : Representations.{u} L) :
    (N.normalizedInflationFunctor.obj Z).coaction =
      @twist B Z.V _ _ _ _ Z.coaction N.determinant.value := by
  let Y := (restrictLieFunctor N.projection N.projection_inclusion N.projection_adjoint).obj Z
  have he : Y.coaction = Z.coaction :=
    restrictLieFunctor_coaction N.projection N.projection_inclusion N.projection_adjoint Z
  exact (pairCharacterTwist_coaction N.determinant Y).trans
    (congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ @twist B Z.V _ _ _ _ c N.determinant.value) he)

theorem normalizedInflationFunctor_coact (Z : Representations.{u} L) :
    (N.normalizedInflationFunctor.obj Z).coact =
      (shift Z.V (N.determinant.value : B)).comp Z.coact := by
  unfold Representations.coact
  rw [N.normalizedInflationFunctor_coaction]
  rfl

/-- A scalar on the compact tangent space is shifted by the derivative
of the same determinant. -/
theorem normalizedInflationFunctor_scalar (Z : Representations.{u} L)
    (t : AlgebraicGroupLieAlgebra ℂ B) (s : ℂ)
    (hs : ∀ z, Z.action (L.inclusion t) z = s • z)
    (w : (N.normalizedInflationFunctor.obj Z).V) :
    let T := N.parabolicPair.inclusion t
    (N.normalizedInflationFunctor.obj Z).action T w =
      (s + N.determinant.differential T) • w := by
  let T := N.parabolicPair.inclusion t
  let z : Z.V := w
  have he : (show Z.V from (N.normalizedInflationFunctor.obj Z).action T z) =
      Z.action (N.projection T) z + N.determinant.differential T • z :=
    pairCharacterTwist_action N.determinant
      ((restrictLieFunctor N.projection N.projection_inclusion N.projection_adjoint).obj Z) T z
  have hp : N.projection T = L.inclusion t := DFunLike.congr_fun N.projection_inclusion t
  rw [hp,hs,← add_smul] at he
  exact he

end ClassicalFPP.SectionFour.RelativeNormalizedInductionData
