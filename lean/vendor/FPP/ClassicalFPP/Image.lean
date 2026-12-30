import SharedGK.Modules.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Semisimple

/-! # Multiplicity in the image of an intertwiner

Postcomposition with an equivariant map identifies its image on a multiplicity
space with the multiplicity space of its image whenever equivariant lifts exist.

Blueprint: classical_fpp.image_core
-/

namespace ClassicalFPP

open Representation
open scoped MonoidAlgebra

variable {k K U V W : Type*} [Field k] [Monoid K]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  {τ : Representation k K U} {ρ : Representation k K V} {σ : Representation k K W}

private def toImage (q : ρ.IntertwiningMap σ) : ρ.IntertwiningMap q.range.toRepresentation :=
  ⟨q.toLinearMap.rangeRestrict, fun g => LinearMap.ext fun v =>
    Subtype.ext (q.isIntertwining ρ σ g v)⟩

/-- If every map from τ into the image of q lifts equivariantly, its multiplicity
space is canonically isomorphic to the range of postcomposition by q. -/
noncomputable def imageMultiplicityEquivOfLift (q : ρ.IntertwiningMap σ)
    (liftMap : ∀ f : τ.IntertwiningMap q.range.toRepresentation,
      ∃ a : τ.IntertwiningMap ρ, ∀ u, q (a u) = (f u : W)) :
    (τ.IntertwiningMap q.range.toRepresentation) ≃ₗ[k]
      (IntertwiningMap.llcomp τ ρ σ q).range := by
  let inclusion : q.range.toRepresentation.IntertwiningMap σ :=
    ⟨q.range.toSubmodule.subtype, fun _ => LinearMap.ext fun _ => rfl⟩
  let post := IntertwiningMap.llcomp τ ρ σ q
  let compare := (IntertwiningMap.llcomp τ q.range.toRepresentation σ inclusion).codRestrict
    post.range fun f => by
      obtain ⟨a, ha⟩ := liftMap f
      exact ⟨a, DFunLike.ext _ _ ha⟩
  refine LinearEquiv.ofBijective compare ⟨?_, ?_⟩
  · intro f g h
    exact DFunLike.ext _ _ fun u =>
      Subtype.ext (DFunLike.congr_fun (congrArg Subtype.val h) u)
  · intro b
    obtain ⟨a, ha⟩ := b.property
    exact ⟨(toImage q).comp a, Subtype.ext ha⟩

/-- For a completely reducible source, equivariant maps to its image all lift. -/
noncomputable def imageMultiplicityEquivOfSemisimple (q : ρ.IntertwiningMap σ)
    [Representation.IsSemisimpleRepresentation ρ] :
    (τ.IntertwiningMap q.range.toRepresentation) ≃ₗ[k]
      (IntertwiningMap.llcomp τ ρ σ q).range := by
  apply imageMultiplicityEquivOfLift q
  let : IsSemisimpleModule k[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  let quotientMap := IntertwiningMap.equivLinearMapAsModule ρ q.range.toRepresentation (toImage q)
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property quotientMap
    q.toLinearMap.surjective_rangeRestrict LinearMap.id
  let sectionMap := (IntertwiningMap.equivLinearMapAsModule q.range.toRepresentation ρ).symm s
  intro f
  exact ⟨sectionMap.comp f, fun u => congrArg Subtype.val (LinearMap.congr_fun hs (f u))⟩

end ClassicalFPP
