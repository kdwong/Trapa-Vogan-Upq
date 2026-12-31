import ClassicalFPP.ZuckermanDerived
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.GKCoordinates.CompactRestriction

universe u

variable {A B C g : Type u} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [Bialgebra ℂ B] [CommRing C] [Bialgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] {R : GKCoordinates C g} [R.Presentation]

/-- Composition of the actual compact restrictions at a fixed Lie algebra. -/
def stages (r : CompactRestriction P Q) (s : CompactRestriction Q R) :
    CompactRestriction P R where
  coordinate := s.coordinate.comp r.coordinate
  tangent := r.tangent.comp s.tangent
  inclusion_eq := by rw [s.inclusion_eq, r.inclusion_eq]; rfl
  tangent_eq Y := by
    change ((tangentFunctional C Y).comp s.coordinate.toCoalgHom.toLinearMap).comp
      r.coordinate.toCoalgHom.toLinearMap = _
    rw [s.tangent_eq, r.tangent_eq]
    rfl
  adjoint_eq := by
    rw [s.adjoint_eq, r.adjoint_eq]
    ext x
    change (TensorProduct.map LinearMap.id s.coordinate.toCoalgHom.toLinearMap)
      ((TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap)
        (P.adjoint.coact x)) = _
    rw [TensorProduct.map_map]
    rfl

end ClassicalFPP.GKCoordinates.CompactRestriction

namespace ClassicalFPP.Representations

universe u

variable {A B C g : Type u} [CommRing A] [Bialgebra ℂ A]
  [CommRing B] [Bialgebra ℂ B] [CommRing C] [Bialgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] {R : GKCoordinates C g} [R.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction Q R)

section

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictCompact Langlands.HarishChandra.ofActions

set_option maxHeartbeats 950000 in
private theorem compactStages_coact (X : Representations.{u} P) :
    (restrictCompact (r.stages s) X).coact =
      (restrictCompact s (restrictCompact r X)).coact := by
  have he : (TensorProduct.map LinearMap.id
          (s.coordinate.comp r.coordinate).toCoalgHom.toLinearMap).comp X.coact =
      (TensorProduct.map LinearMap.id s.coordinate.toCoalgHom.toLinearMap).comp
        ((TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap).comp X.coact) := by
    ext v
    simp only [LinearMap.comp_apply, TensorProduct.map_map]
    rfl
  have h := congrArg (fun a : X.V →ₗ[ℂ] X.V ⊗[ℂ] B ↦
      (TensorProduct.map LinearMap.id s.coordinate.toCoalgHom.toLinearMap).comp a)
      (restrictCompact_coact r X).symm
  exact (((restrictCompact_coact (r.stages s) X).trans he).trans h).trans
    (restrictCompact_coact s (restrictCompact r X)).symm

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private def compactStagesIso (X : Representations.{u} P) :
    restrictCompact s (restrictCompact r X) ≅ restrictCompact (r.stages s) X := by
  refine isoOfLinearEquiv (X := restrictCompact s (restrictCompact r X))
    (Y := restrictCompact (r.stages s) X)
    (LinearEquiv.refl ℂ X.V) ⟨fun _ _ ↦ rfl, ?_⟩
  change (restrictCompact (r.stages s) X).coact.comp (LinearMap.id : Module.End ℂ X.V) =
    (TensorProduct.map (LinearMap.id : Module.End ℂ X.V) (LinearMap.id : Module.End ℂ C)).comp
      (restrictCompact s (restrictCompact r X)).coact
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
  exact compactStages_coact r s X

end

/-- Successive restrictions have the same Lie action and rational coaction
as restriction along the composite compact-group map. -/
def restrictCompactStages :
    restrictCompactFunctor r ⋙ restrictCompactFunctor s ≅
      restrictCompactFunctor (r.stages s) :=
  NatIso.ofComponents (compactStagesIso r s) (by intro X Y f; exact hom_ext rfl)

/-- The algebraic Zuckerman functors compose by the uniqueness of the
right adjoint to compact restriction. -/
def zuckermanStages (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) :
    zuckermanFunctor (Q := R) hQ s.coordinate.toCoalgHom.toLinearMap ⋙
      zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap ≅
    zuckermanFunctor (Q := R) hP (r.stages s).coordinate.toCoalgHom.toLinearMap :=
  Adjunction.rightAdjointUniq
    (((restrictCompactZuckermanAdjunction r hP).comp
      (restrictCompactZuckermanAdjunction s hQ)).ofNatIsoLeft
        (restrictCompactStages r s))
    (restrictCompactZuckermanAdjunction (r.stages s) hP)

/-- Deriving the composite Zuckerman functor computes the derived functor
of the composite compact restriction. This does not identify a single
cohomological degree with an iterated derived degree. -/
def zuckermanStages_rightDerived
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hR : EnvelopingCoaction.PreservesBracket R.adjoint) (n : ℕ) :
    letI := enoughInjectives hR
    (zuckermanFunctor (Q := R) hQ s.coordinate.toCoalgHom.toLinearMap ⋙
      zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap).rightDerived n ≅
    (zuckermanFunctor (Q := R) hP
      (r.stages s).coordinate.toCoalgHom.toLinearMap).rightDerived n := by
  letI := enoughInjectives hR
  let e := zuckermanStages r s hP hQ
  exact
    { hom := e.hom.rightDerived n
      inv := e.inv.rightDerived n
      hom_inv_id := by
        rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
      inv_hom_id := by
        rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id] }

end ClassicalFPP.Representations
