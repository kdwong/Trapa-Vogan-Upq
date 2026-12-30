import AlgebraicFPP.AlgebraicCover
import ClassicalFPP.PairCoordinateAdjointTransport
import SharedGK.Modules.Structure

/-! Equivariance of algebraic pairs with connected compact group. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
variable (P : GKCoordinates A g) [R : P.Presentation] (Q : GKCoordinates B h) [S : Q.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

/-- For connected compact groups the tangent identity determines the
adjoint compatibility required of a covering. -/
def AlgebraicCover.ofConnected (r : A →ₐc[ℂ] B) (hr : Function.Injective r)
    (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1) (j : h ≃ₗ⁅ℂ⁆ g)
    (hj : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap r D)) :
    AlgebraicCover P Q :=
  ⟨r,hr,S.separates,j,hj,pairCoordinate_adjoint_of_connected P Q r j.toLieHom S.separates hc
    R.adjoint_differential S.adjoint_differential hj⟩

/-- An inclusion preserving the compact differential is equivariant
for the adjoint coactions when the compact group is connected. -/
theorem GKCoordinates.inclusion_adjoint (T : GKCoordinates B g) [V : T.Presentation]
    (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = T.inclusion) :
    (j.toLinearMap.rTensor B).comp Q.adjoint.coact = T.adjoint.coact.comp j.toLinearMap := by
  letI := Q.adjoint
  letI := T.adjoint
  apply colinear_of_lieIntertwining_of_connected S.separates hc j.toLinearMap
  intro D x
  change j (coactComponent (tangentFunctional B D) x) =
    coactComponent (tangentFunctional B D) (j x)
  rw [S.adjoint_differential,V.adjoint_differential,j.map_lie]
  exact congrArg (fun y : g ↦ ⁅y,j x⁆) (DFunLike.congr_fun hj D)

end ClassicalFPP
