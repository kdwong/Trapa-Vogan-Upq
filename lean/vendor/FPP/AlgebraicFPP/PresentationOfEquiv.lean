import AlgebraicFPP.PairEquations
import ClassicalFPP.ProductAdjointAction

/-! Realization of coordinate algebras of arbitrary size by a specified
small coordinate algebra. -/
noncomputable section
open WithConv Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule TauCeti.Comodule
variable {A g : Type*} {B : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]

theorem tangent_inverse (f : A ≃ₐc[ℂ] B) (D : AlgebraicGroupLieAlgebra ℂ B) :
    coordinateTangentMap f.symm.toBialgHom (coordinateTangentMap f.toBialgHom D) = D := by
  apply tangentFunctional_injective
  ext b
  rw [coordinateTangentMap_functional,coordinateTangentMap_functional,
    LinearMap.comp_apply,LinearMap.comp_apply]
  change tangentFunctional B D (f (f.symm b)) = _
  rw [BialgEquiv.apply_symm_apply]

variable (P : GKCoordinates A g) (f : A ≃ₐc[ℂ] B)

/-- Write the same adjoint coaction in the second Hopf algebra. -/
def translatedPair : GKCoordinates B g where
  inclusion := P.inclusion.comp (coordinateTangentMap f.toBialgHom)
  adjoint := letI := P.adjoint
             Corestrict (M := g) f.toBialgHom.toCoalgHom

theorem translated_point (p : Points B) (x : g) :
    atPoint p.ofConv (translatedPair P f).adjoint x =
    atPoint (pointPullback f.toBialgHom p).ofConv P.adjoint x := by
  change LinearMap.tensorComponent p.ofConv.toLinearMap
    (TensorProduct.map LinearMap.id f.toBialgHom.toCoalgHom.toLinearMap (P.adjoint.coact x)) = _
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
  rfl

variable [Algebra.FiniteType ℂ B] [FiniteDimensional ℂ g]

/-- The ABPTV group consists of the complex points of the second algebra.
The given isomorphism identifies its coordinate algebra with the first one. -/
def presentationOfEquiv (hr : IsLinearlyReductive.{0} B)
    (hi : Function.Injective P.inclusion)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hd : ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      LinearMap.tensorComponent (tangentFunctional A D) (P.adjoint.coact x) = ⁅P.inclusion D,x⁆)
    (he : ∀ (p : WithConv (A →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ A),
      atPoint p.ofConv P.adjoint (P.inclusion D) = P.inclusion (conjugateTangent p D)) :
    P.Presentation := by
  let Q := translatedPair P f
  have hB : AlgebraicPointsSeparate B :=
    fun _ _ h ↦ (affine B).separates fun p ↦ h p.ofConv
  have h₁ : Function.Injective Q.inclusion :=
    hi.comp (Function.LeftInverse.injective (tangent_inverse f))
  have h₂ : EnvelopingCoaction.PreservesBracket Q.adjoint :=
    corestrict_preserves_bracket P.adjoint hb f.toBialgHom
  have h₃ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g) :
      LinearMap.tensorComponent (tangentFunctional B D) (Q.adjoint.coact x) =
        ⁅Q.inclusion D,x⁆ := by
    change LinearMap.tensorComponent (tangentFunctional B D)
      (TensorProduct.map LinearMap.id f.toBialgHom.toCoalgHom.toLinearMap (P.adjoint.coact x)) =
      ⁅P.inclusion (coordinateTangentMap f.toBialgHom D),x⁆
    rw [LinearMap.tensorComponent_map,LinearMap.id_apply,← coordinateTangentMap_functional,hd]
  have h₄ (p : Points B) (D : AlgebraicGroupLieAlgebra ℂ B) :
      atPoint p.ofConv Q.adjoint (Q.inclusion D) = Q.inclusion (conjugateTangent p D) := by
    change atPoint p.ofConv (translatedPair P f).adjoint
      (P.inclusion (coordinateTangentMap f.toBialgHom D)) =
      P.inclusion (coordinateTangentMap f.toBialgHom (conjugateTangent p D))
    rw [translated_point,he,conjugate_tangent_map _ hB]
  let H := of_pair Q hr h₁ h₂ h₃ h₄
  refine
    { K := Points B
      pair := H
      coord := f
      tangent := coordinateTangentMap f.toBialgHom
      onto := ?_
      differential := fun Y ↦ (coordinateTangentMap_functional f.toBialgHom Y).symm
      embedding := fun _ ↦ rfl
      adjoint := ?_ }
  · intro D
    refine ⟨coordinateTangentMap f.symm.toBialgHom D,?_⟩
    apply tangentFunctional_injective
    ext a
    rw [coordinateTangentMap_functional,coordinateTangentMap_functional,
      LinearMap.comp_apply,LinearMap.comp_apply]
    change tangentFunctional A D (f.symm (f a)) = _
    rw [BialgEquiv.symm_apply_apply]
  intro k
  exact LinearMap.ext fun x ↦ (translated_point P f k x).symm

end ClassicalFPP.ABPTV
