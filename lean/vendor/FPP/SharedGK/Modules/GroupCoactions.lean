import SharedGK.Modules.Basic

/-! Coactions of the rational factors of the two actions. -/

noncomputable section
open Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
namespace ABPTV

variable {K : Type} [Group K] (H : HarishChandraPair K g)

/-- Coordinate equations of a given algebraic Harish–Chandra pair. -/
def coordinates : GKCoordinates H.group.Coord g where
  inclusion := H.embedding
  adjoint := (rational_iff_unique_coaction.mp H.rational).choose

theorem adjoint_action : action H.group (coordinates H).adjoint = H.adjoint :=
  (rational_iff_unique_coaction.mp H.rational).choose_spec.1

/-- The identity presentation with any coaction realizing the specified adjoint action. -/
def present (P : GKCoordinates H.group.Coord g)
    (hi : P.inclusion = H.embedding) (ha : action H.group P.adjoint = H.adjoint) :
    P.Presentation where
  K := K
  pair := H
  coord := BialgEquiv.refl ℂ _
  tangent := id
  onto := Function.surjective_id
  differential := fun _ ↦ rfl
  embedding := fun Y ↦ DFunLike.congr_fun hi Y
  adjoint := fun k ↦ DFunLike.congr_fun ha k

/-- Presentation of the adjoint coaction on the given group. -/
abbrev canonicalPresentation : (coordinates H).Presentation :=
  present H (coordinates H) rfl (adjoint_action H)

end ABPTV
end ClassicalFPP

open ClassicalFPP ClassicalFPP.ABPTV
namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K : Type} [Group K] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} (X : GK.{u} H)

/-- The coefficient map of the given rational compact action. -/
@[instance_reducible] def coaction : TauCeti.Comodule ℂ H.group.Coord X.V :=
  comoduleEquiv.symm ((H.group.comoduleEquivRational X.V).symm ⟨X.compactAction, X.isGK.1⟩)

abbrev coact := X.coaction.coact

theorem coaction_action : action H.group X.coaction = X.compactAction :=
  congrArg Subtype.val ((H.group.comoduleEquivRational X.V).apply_symm_apply
    ⟨X.compactAction, X.isGK.1⟩)

theorem coaction_equations : (coordinates H).Equations X.coaction X.lieAction := by
  apply ((canonicalPresentation H).isGKModule_iff _ _).mp
  have ha : (canonicalPresentation H).action X.coaction = X.compactAction := by
    apply MonoidHom.ext
    intro k
    apply LinearMap.ext
    intro x
    exact ((canonicalPresentation H).action_apply X.coaction k x).trans
      (LinearMap.congr_fun (DFunLike.congr_fun X.coaction_action k) x)
  rw [ha]
  exact X.isGK

theorem coaction_map {Y : GK.{u} H} (f : X ⟶ Y) :
    (linear f).rTensor H.group.Coord ∘ₗ X.coact = Y.coact ∘ₗ linear f := by
  let q : (action H.group X.coaction).IntertwiningMap (action H.group Y.coaction) :=
    ⟨linear f, fun k ↦ by
      rw [X.coaction_action, Y.coaction_action]
      exact LinearMap.ext (group f k)⟩
  exact ((H.group.comoduleHomEquiv (asComodule X.coaction)
    (asComodule Y.coaction)).symm q).commute.symm

end Langlands.HarishChandra.GK
