import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.ParabolicInflation
import ClassicalFPP.PairTensor
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.InjectiveCorestriction
import ClassicalFPP.LieRestrictionInduction

/-! Simultaneous coordinate and Lie transport of algebraic-joint modules. -/

noncomputable section
open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 235000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates B g) (Q : GKCoordinates C h)
  (φ : B →ₐc[ℂ] C) (j : h →ₗ⁅ℂ⁆ g)

def coordinateRestrictedPair : GKCoordinates C g where
  inclusion := P.inclusion.comp (coordinateTangentMap φ)
  adjoint := corestrictRationalComodule φ.toCoalgHom P.adjoint

def coordinatePairRestriction :
    GKCoordinates.CompactRestriction P (coordinateRestrictedPair P φ) where
  coordinate := φ
  tangent := coordinateTangentMap φ
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional φ D).symm
  adjoint_eq := rfl

theorem pairCoordinate_corestrict_atPoint
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : TauCeti.Comodule ℂ B V) (k : C →ₐ[ℂ] ℂ) (v : V) :
    atPoint k (corestrictRationalComodule φ.toCoalgHom d) v =
      atPoint (k.comp φ.toAlgHom) d v := by
  change LinearMap.tensorComponent k.toLinearMap
      (TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap (d.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

variable
  (hinc : ∀ D : AlgebraicGroupLieAlgebra ℂ C,
    j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
  (hadj : ∀ (k : C →ₐ[ℂ] ℂ) (z : h),
    j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toAlgHom) P.adjoint (j z))
  (hC : AlgebraicPointsSeparate C)

variable [R : P.Presentation] [S : Q.Presentation]

/-- Pull back both actions on the original vector space.  The intermediate
Lie algebra need not form a Harish–Chandra pair with the new compact group. -/
@[instance_reducible] def pairCoordinateTransport (X : Representations.{u} P) : Representations.{u} Q := by
  let d := corestrictRationalComodule φ.toCoalgHom X.coaction
  refine Representations.ofCoaction X.V (X.action.comp j) d ?_ ?_
  · intro D
    apply LinearMap.ext
    intro v
    change X.action (j (Q.inclusion D)) v =
      LinearMap.tensorComponent (tangentFunctional C D)
        (TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap (X.coact v))
    rw [hinc, LinearMap.tensorComponent_map, LinearMap.id_apply, ← coordinateTangentMap_functional]
    exact LinearMap.congr_fun (X.differential _) v
  · letI := Q.adjoint
    letI := d
    letI := tensor ℂ C h X.V
    let F := TensorProduct.lift (X.action.comp j).toLinearMap
    refine ⟨⟨F, ?_⟩, rfl⟩
    apply colinear_of_algebraicPoints hC
    intro k
    change ∀ v, (F.comp (atPoint k (tensor ℂ C h X.V))) v = ((atPoint k d).comp F) v
    suffices F.comp (atPoint k (tensor ℂ C h X.V)) = (atPoint k d).comp F from
      LinearMap.congr_fun this
    apply TensorProduct.ext'
    intro x v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, atPoint_tensor k Q.adjoint d]
    change X.action (j (atPoint k Q.adjoint x)) (atPoint k
      (corestrictRationalComodule φ.toCoalgHom X.coaction) v) =
        atPoint k (corestrictRationalComodule φ.toCoalgHom X.coaction) (X.action (j x) v)
    rw [hadj, pairCoordinate_corestrict_atPoint, pairCoordinate_corestrict_atPoint, X.atPoint_action]

theorem pairCoordinateTransport_V (X : Representations.{u} P) :
    (pairCoordinateTransport P Q φ j hinc hadj hC X).V = X.V := rfl

theorem pairCoordinateTransport_action (X : Representations.{u} P) :
    (pairCoordinateTransport P Q φ j hinc hadj hC X).action = X.action.comp j := rfl

theorem pairCoordinateTransport_coaction (X : Representations.{u} P) :
    (pairCoordinateTransport P Q φ j hinc hadj hC X).coaction =
      corestrictRationalComodule φ.toCoalgHom X.coaction :=
  S.action_injective (Representations.action_coaction (pairCoordinateTransport P Q φ j hinc hadj hC X))

/-- Coordinate transport also transports the actual pair morphisms,
with their original underlying linear maps. -/
def pairCoordinateTransportFunctor : Representations.{u} P ⥤ Representations.{u} Q where
  obj := pairCoordinateTransport P Q φ j hinc hadj hC
  map {X Y} a := Representations.ofMap (Representations.linearMap (X := X) (Y := Y) a) (by
    have ha := Representations.morphism_intertwines a
    refine ⟨fun x v ↦ ha.1 (j x) v, ?_⟩
    unfold Representations.coact
    rw [pairCoordinateTransport_coaction, pairCoordinateTransport_coaction]
    symm
    apply colinear_of_algebraicPoints hC
    intro p v
    rw [pairCoordinate_corestrict_atPoint, pairCoordinate_corestrict_atPoint]
    exact (atPoint_natural (p.comp φ.toAlgHom) _ ha.2.symm v).symm)
  map_id _ := Representations.hom_ext rfl
  map_comp _ _ := Representations.hom_ext rfl

theorem pairCoordinateTransportFunctor_map_linearMap {X Y : Representations.{u} P} (a : X ⟶ Y) :
    Representations.linearMap ((pairCoordinateTransportFunctor P Q φ j hinc hadj hC).map a) =
      Representations.linearMap a := rfl

theorem restrictCompact_corestrict {P₁ : GKCoordinates C g} [P₁.Presentation]
    (r : GKCoordinates.CompactRestriction P P₁) (X : Representations.{u} P) :
    (Representations.restrictCompact r X).coaction =
      corestrictRationalComodule r.coordinate.toCoalgHom X.coaction :=
  Representations.restrictCompact_coaction r X

end ClassicalFPP.SectionFour
