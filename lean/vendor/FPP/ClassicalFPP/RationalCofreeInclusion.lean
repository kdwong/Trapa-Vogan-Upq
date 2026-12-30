import ClassicalFPP.RationalAdjunction

/-! The embedding of the rational adjoint into the cofree comodule. -/
noncomputable section
open scoped TensorProduct
open TauCeti.Comodule ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 370000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Representations
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

local notation "Hom" => TauCeti.Comodule.Hom ℂ A
universe v

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [cV : TauCeti.Comodule ℂ A V]
  (act : g →ₗ⁅ℂ⁆ Module.End ℂ V) (S : TauCeti.Subcomodule ℂ A V)
  (hstable : ∀ x v, v ∈ S → act x v ∈ S)

theorem ofStableSubcomodule_coaction
    (hD : ∀ D v, v ∈ S → act (P.inclusion D) v =
      TauCeti.Comodule.coactComponent (tangentFunctional A D) v)
    (hcov : letI := P.adjoint
      letI := TauCeti.Comodule.tensor ℂ A g V
      ∃ f : Hom (g ⊗[ℂ] V) V, f.toLinearMap = TensorProduct.lift act.toLinearMap) :
    (ofStableSubcomodule (P := P) act S hstable hD hcov).coaction = S.instComodule :=
  R.action_injective (action_coaction _)

theorem ofStableSubcomodule_coact_apply
    (hD : ∀ D v, v ∈ S → act (P.inclusion D) v =
      TauCeti.Comodule.coactComponent (tangentFunctional A D) v)
    (hcov : letI := P.adjoint
      letI := TauCeti.Comodule.tensor ℂ A g V
      ∃ f : Hom (g ⊗[ℂ] V) V, f.toLinearMap = TensorProduct.lift act.toLinearMap)
    (x : (ofStableSubcomodule (P := P) act S hstable hD hcov).V) :
    S.toSubmodule.subtype.rTensor A
        ((ofStableSubcomodule (P := P) act S hstable hD hcov).coact x) =
      cV.coact (S.toSubmodule.subtype x) := by
  unfold Representations.coact
  rw [ofStableSubcomodule_coaction]
  exact S.subtype.map_coact_apply x

end Representations

universe u
variable {A B g l : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
  {H X : Type u} [AddCommGroup H] [Module ℂ H] [AddCommGroup X] [Module ℂ X]
  (W : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (σ : g →ₗ⁅ℂ⁆ Module.End ℂ H) (e : H →ₗ[ℂ] W.V) (r : A →ₗ[ℂ] B)

local notation "M" => RationalAdjunction.module (P := P) W hP σ e r
local notation "i" => RationalAdjunction.cofreeInclusion (P := P) W hP σ e r

/-- Inclusion into the cofree comodule retains the coaction of the
rational right-adjoint construction. -/
theorem RationalAdjunction.cofreeInclusion_coaction (x : (M).V) :
    (i).rTensor A ((M).coact x) = (cofree (B := A) (H := H)).coact ((i) x) := by
  letI := cofree (B := A) (H := H)
  unfold RationalAdjunction.cofreeInclusion RationalAdjunction.module
  apply Representations.ofStableSubcomodule_coact_apply

end ClassicalFPP
