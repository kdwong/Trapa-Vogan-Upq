import SharedGK.Modules.Basic
import SharedGK.Subquotients.Constituents

/-! Subquotients are independent of the representative of an isomorphism class. -/

noncomputable section
open CategoryTheory ClassicalFPP Langlands.RealCoveringGroups
namespace Langlands.HarishChandra.GK

universe u
variable {K : Type} [Group K] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {M N : GK.{u} H}
  (Y : JointRepresentation.{u} K g)

private theorem jointSubquotient_of_iso (e : M ≅ N)
    (h : Y.IsJointSubquotient M.toJointRepresentation H) :
    Y.IsJointSubquotient N.toJointRepresentation H := by
  obtain ⟨f, hf, hg⟩ := (nonempty_iso_iff M N).mp ⟨e⟩
  obtain ⟨hY, _, S, hS, i, q, hi, hq, hinj, hsurj⟩ := h
  refine ⟨hY, N.isGK, S, hS, f.toLinearMap.comp i, q, ⟨?_, ?_⟩,
    hq, f.injective.comp hinj, hsurj⟩
  · intro k v
    exact (congrArg f (hi.1 k v)).trans (hf k (i v))
  · intro x v
    exact (congrArg f (hi.2 x v)).trans (hg x (i v))

theorem jointSubquotient_iff_of_iso (e : M ≅ N) :
    Y.IsJointSubquotient M.toJointRepresentation H ↔
      Y.IsJointSubquotient N.toJointRepresentation H :=
  ⟨jointSubquotient_of_iso Y e, jointSubquotient_of_iso Y e.symm⟩

end Langlands.HarishChandra.GK
