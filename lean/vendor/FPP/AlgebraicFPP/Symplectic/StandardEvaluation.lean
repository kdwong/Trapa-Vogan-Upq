import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.PairSubquotients
import ClassicalFPP.RationalPointSeparation

/-! Separation by the inducing coefficient in the algebraic compact picture. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {L : GKCoordinates B l} [L.Presentation] {j : l →ₗ⁅ℂ⁆ g}
  {M : Representations.{0} Q} {W : Representations.{0} L}

def SeparatingCoefficient (j : l →ₗ⁅ℂ⁆ g) (M : Representations.{0} Q)
    (W : Representations.{0} L) (e : M.V →ₗ[ℂ] W.V) : Prop :=
  IntertwinesRestriction j LinearMap.id M W e ∧
    ∀ (T : Representations.{0} Q) (f : T.V →ₗ[ℂ] M.V), T.Intertwines M f →
      (∀ v, e (f v) = 0) → f = 0

theorem IsCoinduced.separating (h : IsCoinduced j W M) :
    ∃ e, SeparatingCoefficient j M W e := by
  obtain ⟨e,he,hU⟩ := h
  refine ⟨e,he,?_⟩
  intro T f hf hz
  have hu := hU T 0 ⟨fun X _ ↦ (map_zero (W.action X)).symm,by simp⟩
  exact hu.unique ⟨hf,LinearMap.ext hz⟩ ⟨intertwines_zero T M,LinearMap.comp_zero _⟩

theorem IsZuckerman.separating (r : GKCoordinates.CompactRestriction P Q)
    {Z : Representations.{0} P} {i : Z.V →ₗ[ℂ] M.V}
    (h : IsZuckerman r.coordinate.toCoalgHom.toLinearMap M Z i)
    {e : M.V →ₗ[ℂ] W.V} (he : SeparatingCoefficient j M W e)
    (T : Z.StableSubmodule) (hz : ∀ v : T.asGK.V, e (i (T.inclusion v)) = 0) :
    T.inclusion = 0 := by
  have hi := (restrictCompact_intertwines_iff r Z M i).mpr h.1
  have hf := intertwines_comp hi (restrictCompact_map r T.inclusion_intertwines)
  have hzero : i.comp T.inclusion = 0 := he.2 _ _ hf hz
  exact h.map_ext T.inclusion_intertwines (intertwines_zero T.asGK Z)
    (hzero.trans (LinearMap.comp_zero i).symm)

end ClassicalFPP.Representations
