import SharedGK.Modules.Basic
import SharedGK.LieInduction.RightAdjoint

/-! Restriction and coinduction for an invariant Lie subalgebra. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.HarishChandraPair

variable {K : Type} [Group K] {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The subalgebra contains the differential of the compact factor and
is invariant under its adjoint action. -/
structure Stable (H : HarishChandraPair K g) (U : LieSubalgebra ℂ g) : Prop where
  contains (Y : H.group.Lie) : H.embedding Y ∈ U
  invariant (k : K) (x : g) : x ∈ U → H.adjoint k x ∈ U

namespace Stable

variable {H : HarishChandraPair K g} {U : LieSubalgebra ℂ g} (h : H.Stable U)

def embedding : H.group.Lie →ₗ⁅ℂ⁆ U where
  toLinearMap := H.embedding.toLinearMap.codRestrict U.toSubmodule h.contains
  map_lie' {x y} := Subtype.ext (H.embedding.map_lie x y)

def subrepresentation : Subrepresentation H.adjoint :=
  ⟨U.toSubmodule, h.invariant⟩

abbrev adjoint : Representation ℂ K U := h.subrepresentation.toRepresentation

private theorem rational : H.group.IsRational h.adjoint := by
  let := H.finite
  refine ⟨fun v ↦ ⟨⊤, by trivial, inferInstance⟩, fun v l ↦ ?_⟩
  obtain ⟨L, hL⟩ := l.exists_extend
  obtain ⟨a, ha⟩ := H.rational.2 (v : g) L
  exact ⟨a, fun k ↦ (ha k).trans (DFunLike.congr_fun hL (h.adjoint k v))⟩

private theorem differential (Y : H.group.Lie) :
    H.group.HasDifferential h.adjoint Y (LieAlgebra.ad ℂ U (h.embedding Y)) := by
  intro v l
  obtain ⟨L, hL⟩ := l.exists_extend
  obtain ⟨a, ha, hd⟩ := H.differential Y (v : g) L
  exact ⟨a, fun k ↦ (ha k).trans (DFunLike.congr_fun hL (h.adjoint k v)),
    hd.trans (DFunLike.congr_fun hL ⁅h.embedding Y, v⁆)⟩

/-- The induced Harish–Chandra pair has the same algebraic group. -/
abbrev pair : HarishChandraPair K U where
  group := H.group
  reductive := H.reductive
  finite := by let := H.finite; infer_instance
  embedding := h.embedding
  injective := fun _ _ e ↦ H.injective (congrArg Subtype.val e)
  adjoint := h.adjoint
  rational := h.rational
  map_lie k x y := Subtype.ext (H.map_lie k x y)
  equivariant k Y := by
    obtain ⟨Z, hZ, he⟩ := H.equivariant k Y
    exact ⟨Z, hZ, Subtype.ext he⟩
  differential := h.differential

end Stable

namespace Stable

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {H : HarishChandraPair K 𝔤} {U : LieSubalgebra ℂ 𝔤} (h : H.Stable U)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Restriction of the Lie action, keeping the entire group action. -/
abbrev restrict : GK.{0} H ⥤ GK.{0} h.pair :=
  GK.pullback (MonoidHom.id K) U.incl (fun X ↦
    ⟨X.isGK.1, fun k u ↦ X.isGK.2.1 k u.val, fun Y ↦ X.isGK.2.2 Y⟩)

instance restriction_additive : h.restrict.Additive where
  map_add := by intros; exact GK.hom_ext rfl

theorem restrict_compactAction (X : GK.{0} H) (k : K) (v : X.V) :
    (h.restrict.obj X).compactAction k v = X.compactAction k v := rfl

theorem restrict_lieAction (X : GK.{0} H) (Y : U) (v : X.V) :
    (h.restrict.obj X).lieAction Y v = X.lieAction Y.val v := rfl

/-- Algebraic Lie coinduction. The counit evaluates at the empty word. -/
def coinduce : GK.{0} h.pair ⥤ GK.{0} H :=
  GK.rightRestrictionAdjoint (H := H) (J := h.pair) (MonoidHom.id K) U.incl (fun X ↦
    ⟨X.isGK.1, fun k u ↦ X.isGK.2.1 k u.val, fun Y ↦ X.isGK.2.2 Y⟩)

def coinductionAdjunction : h.restrict ⊣ h.coinduce :=
  GK.restrictionAdjunction (H := H) (J := h.pair) (MonoidHom.id K) U.incl (fun X ↦
    ⟨X.isGK.1, fun k u ↦ X.isGK.2.1 k u.val, fun Y ↦ X.isGK.2.2 Y⟩)

instance coinduction_additive : h.coinduce.Additive := h.coinductionAdjunction.right_adjoint_additive

end Stable
end Langlands.RealCoveringGroups.HarishChandraPair
