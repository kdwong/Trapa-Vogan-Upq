import SharedGK.Modules.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import SharedGK.LieInduction.RightAdjoint
import SharedGK.Resolutions.Injectives
import Mathlib.CategoryTheory.Abelian.RightDerived

/-! Restriction of algebraic group actions and its derived right adjoint. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra

namespace Langlands.RealCoveringGroups

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]

/-- A homomorphism of compact factors with its comorphism on the coordinate
rings and its derivative. The ambient Lie algebra is fixed. -/
structure HarishChandraPair.CompactMap (J : HarishChandraPair L g)
    (H : HarishChandraPair K g) where
  hom : L →* K
  coordinate : H.group.Coord →ₐc[ℂ] J.group.Coord
  pullback (l : L) : (J.group.point l).comp coordinate.toAlgHom = H.group.point (hom l)
  tangent : J.group.Lie →ₗ⁅ℂ⁆ H.group.Lie
  embedding : J.embedding = H.embedding.comp tangent
  differential (Y : J.group.Lie) :
    (J.group.tangent Y).comp coordinate.toCoalgHom.toLinearMap = H.group.tangent (tangent Y)
  adjoint (l : L) : J.adjoint l = H.adjoint (hom l)

namespace HarishChandraPair.CompactMap

variable {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem restricted (X : GK.{0} H) :
    IsGKModule J (X.compactAction.comp r.hom) (X.lieAction.comp (LieHom.id : g →ₗ⁅ℂ⁆ g)) := by
  have point (l : L) (v : H.group.Coord) :
      J.group.point l (r.coordinate v) = H.group.point (r.hom l) v :=
    DFunLike.congr_fun (r.pullback l) v
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    obtain ⟨U,hv,hfin⟩ := X.isGK.1.1 v
    exact ⟨⟨U.toSubmodule, fun l ↦ U.apply_mem_toSubmodule (r.hom l)⟩, hv, hfin⟩
  · intro v f
    obtain ⟨u,hu⟩ := X.isGK.1.2 v f
    exact ⟨r.coordinate u, fun l ↦ (point l u).trans (hu (r.hom l))⟩
  · intro l x v
    rw [r.adjoint]
    exact X.isGK.2.1 (r.hom l) x v
  · intro Y v f
    obtain ⟨u,hu,hd⟩ := X.isGK.2.2 (r.tangent Y) v f
    rw [r.embedding]
    exact ⟨r.coordinate u, fun l ↦ (point l u).trans (hu (r.hom l)),
      (LinearMap.congr_fun (r.differential Y) u).trans hd⟩

/-- Change the compact factor by the given homomorphism, retaining the Lie action. -/
abbrev restrict : GK.{0} H ⥤ GK.{0} J :=
  GK.pullback r.hom (LieHom.id : g →ₗ⁅ℂ⁆ g) r.restricted

instance restriction_additive : r.restrict.Additive where
  map_add := by intros; exact GK.hom_ext rfl

theorem restrict_compactAction (X : GK.{0} H) (l : L) (v : X.V) :
    (r.restrict.obj X).compactAction l v = X.compactAction (r.hom l) v := rfl

theorem restrict_lieAction (X : GK.{0} H) (Y : g) (v : X.V) :
    (r.restrict.obj X).lieAction Y v = X.lieAction Y v := rfl

/-- Algebraic Zuckerman induction with its equivariant evaluation. -/
def zuckerman : GK.{0} J ⥤ GK.{0} H :=
  GK.rightRestrictionAdjoint r.hom LieHom.id r.restricted

def zuckermanAdjunction : r.restrict ⊣ r.zuckerman :=
  GK.restrictionAdjunction r.hom LieHom.id r.restricted

instance zuckerman_additive : r.zuckerman.Additive := r.zuckermanAdjunction.right_adjoint_additive

/-- The right derived Zuckerman functors. -/
def rightZuckerman (n : ℕ) : GK.{0} J ⥤ GK.{0} H :=
  r.zuckerman.rightDerived n

end HarishChandraPair.CompactMap
end Langlands.RealCoveringGroups
