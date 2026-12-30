import AlgebraicFPP.PairEquations
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.PairHeckeRestriction
import SharedGK.Modules.Structure

/-! Restriction of arbitrary algebraic pairs along a closed compact subgroup. -/

noncomputable section
open WithConv Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule TauCeti.Comodule

variable {A g : Type*} {B : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates A g) (r : A →ₐc[ℂ] B)

/-- Restrict the compact action while retaining the full Lie algebra. -/
def compactPullback : GKCoordinates B g where
  inclusion := P.inclusion.comp (coordinateTangentMap r)
  adjoint := letI := P.adjoint
             Corestrict (M := g) r.toCoalgHom

local notation "Q" => compactPullback P r

def compactPullbackMap : GKCoordinates.CompactRestriction P (Q) where
  coordinate := r
  tangent := coordinateTangentMap r
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional r D).symm
  adjoint_eq := rfl

theorem compactPullback_point (p : Points B) (x : g) :
    atPoint p.ofConv (Q).adjoint x = atPoint (pointPullback r p).ofConv P.adjoint x := by
  change LinearMap.tensorComponent p.ofConv.toLinearMap
    (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (P.adjoint.coact x)) = _
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
  rfl

/-- A linearly reductive closed subgroup gives an algebraic Harish-Chandra
pair. Equivariance of the tangent inclusion follows from that of the
original pair, also when its Lie algebra has a nontrivial centre. -/
@[instance_reducible] def compactPullbackPresentation
    [Algebra.FiniteType ℂ A] [FiniteDimensional ℂ g]
    (R : P.Presentation) (hs : Function.Surjective r)
    (hB : AlgebraicPointsSeparate B) (hr : IsLinearlyReductive.{0} B) :
    (Q).Presentation := by
  letI : Algebra.FiniteType ℂ B := Algebra.FiniteType.of_surjective r.toAlgHom hs
  have hi : Function.Injective (Q).inclusion := by
    intro D E he
    have h : coordinateTangentMap r D = coordinateTangentMap r E := R.injective he
    apply tangentFunctional_injective
    ext b
    obtain ⟨a,rfl⟩ := hs b
    have heq := congrArg (fun z ↦ tangentFunctional A z a) h
    rw [coordinateTangentMap_functional,coordinateTangentMap_functional] at heq
    exact heq
  have hb : EnvelopingCoaction.PreservesBracket (Q).adjoint :=
    corestrict_preserves_bracket P.adjoint R.preservesBracket r
  have hd (D : AlgebraicGroupLieAlgebra ℂ B) (x : g) :
      LinearMap.tensorComponent (tangentFunctional B D) ((Q).adjoint.coact x) =
        ⁅(Q).inclusion D,x⁆ := by
    change LinearMap.tensorComponent (tangentFunctional B D)
      (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (P.adjoint.coact x)) = _
    rw [LinearMap.tensorComponent_map,LinearMap.id_apply,← coordinateTangentMap_functional]
    exact R.adjoint_differential (coordinateTangentMap r D) x
  have he (p : Points B) (D : AlgebraicGroupLieAlgebra ℂ B) :
      atPoint p.ofConv (Q).adjoint ((Q).inclusion D) = (Q).inclusion (conjugateTangent p D) := by
    change atPoint p.ofConv (Q).adjoint (P.inclusion (coordinateTangentMap r D)) =
      P.inclusion (coordinateTangentMap r (conjugateTangent p D))
    rw [compactPullback_point,R.equivariance,conjugate_tangent_map _ hB]
  let H := of_pair (Q) hr hi hb hd he
  exact present H (Q) rfl rfl

end ClassicalFPP.ABPTV
