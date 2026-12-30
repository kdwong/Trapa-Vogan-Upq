import ClassicalFPP.CompactRestrictionFunctor

/-! Compact equivariance under restriction, independently of the Lie homomorphism. -/
noncomputable section

open CategoryTheory TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [S : Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)

local notation "c" => r.coordinate.toCoalgHom.toLinearMap


variable {l : Type u} [LieRing l] [LieAlgebra ℂ l] {L : GKCoordinates B l} [L.Presentation]

theorem restrictCompact_colinear_iff (X : Representations.{u} P) (Y : Representations.{u} L)
    (f : X.V →ₗ[ℂ] Y.V) :
    (Y.coact.comp f = (TensorProduct.map f LinearMap.id).comp (restrictCompact r X).coact) ↔
      Y.coact.comp f = (TensorProduct.map f c).comp X.coact := by
  have h : (TensorProduct.map f LinearMap.id).comp (restrictCompact r X).coact =
      (TensorProduct.map f c).comp X.coact := by
    rw [restrictCompact_coact]
    change (TensorProduct.map f (LinearMap.id : Module.End ℂ B)).comp
      ((TensorProduct.map (LinearMap.id : Module.End ℂ X.V) c).comp X.coact) = _
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  exact ⟨fun hf ↦ hf.trans h, fun hf ↦ hf.trans h.symm⟩

theorem restricted_generator (X : Representations.{u} P)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (a : TauCeti.Comodule ℂ A V)
    (j : V →ₗ[ℂ] X.V) (hj : j.rTensor A ∘ₗ a.coact = X.coact ∘ₗ j) :
    letI := a
    j.rTensor B ∘ₗ (Corestrict (M := V) r.coordinate.toCoalgHom).coact =
      (restrictCompact r X).coact.comp j := by
  letI := a
  letI := X.coaction
  letI : TauCeti.Comodule ℂ B V := Corestrict r.coordinate.toCoalgHom
  letI : TauCeti.Comodule ℂ B X.V := Corestrict r.coordinate.toCoalgHom
  rw [restrictCompact_coact]
  exact (corestrictHom r.coordinate.toCoalgHom (⟨j,hj⟩ : Hom ℂ A V X.V)).map_coact

end ClassicalFPP.Representations
