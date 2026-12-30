import SharedGK.Modules.Basic
import SharedGK.Modules.GroupCoactions

/-! Algebraic actions and intertwining maps from their coefficient maps. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP ClassicalFPP.ABPTV
open scoped TensorProduct

namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K : Type} [Group K] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {V : Type u} [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ H.group.Coord V)
  (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hc : (coordinates H).Equations c σ)

theorem action_eq (H : HarishChandraPair K g) (c : TauCeti.Comodule ℂ H.group.Coord V) :
    (canonicalPresentation H).action c = action H.group c :=
  MonoidHom.ext fun k ↦ LinearMap.ext fun v ↦ (canonicalPresentation H).action_apply c k v

include hc in
theorem compatible_of_equations : IsGKModule H (action H.group c) σ := by
  rw [← action_eq]
  exact ((canonicalPresentation H).isGKModule_iff _ _).mpr hc

/-- The actions on the original vector space determine the object. -/
abbrev ofCoaction : GK.{u} H := ofActions (compatible_of_equations c σ hc)

theorem coaction_ofCoaction : (ofCoaction c σ hc).coaction = c :=
  (rational_iff_unique_coaction.mp ((ofCoaction c σ hc).isGK.1)).unique
    (coaction_action _) rfl

variable {X Y : GK.{u} H}

/-- A linear map on the two given spaces intertwines the compact actions
if and only if it commutes with their canonical coactions. -/
theorem colinear (f : X.V →ₗ[ℂ] Y.V) :
    f.rTensor H.group.Coord ∘ₗ X.coact = Y.coact ∘ₗ f ↔
      ∀ k v, f (X.compactAction k v) = Y.compactAction k (f v) := by
  have h := (canonicalPresentation H).colinear_iff X.coaction Y.coaction f
  rw [action_eq, action_eq, X.coaction_action, Y.coaction_action] at h
  exact h

end Langlands.HarishChandra.GK
