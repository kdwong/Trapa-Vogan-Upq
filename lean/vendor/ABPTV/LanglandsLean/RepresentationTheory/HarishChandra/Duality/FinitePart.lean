import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteVectors
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction

/-! # The locally finite part and rational dual action -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {G : ComplexAffineGroup K}

open WithConv
open scoped TensorProduct

/-- Group inversion is dual to the antipode on regular functions. -/
theorem point_inv (k : K) (a : G.Coord) :
    G.point k⁻¹ a = G.point k (HopfAlgebra.antipode ℂ a) := by
  let p (x : K) := toConv (G.point x).toLinearMap
  let q := toConv ((G.point k).toLinearMap.comp (HopfAlgebra.antipode ℂ))
  have hl : p k⁻¹ * p k = 1 := by
    apply WithConv.ext
    refine LinearMap.ext fun b ↦ ?_
    have e (t : G.Coord ⊗[ℂ] G.Coord) :
        LinearMap.mul' ℂ ℂ (TensorProduct.map (p k⁻¹).ofConv (p k).ofConv t) =
          G.point k⁻¹ (TensorProduct.rid ℂ G.Coord ((G.point k).toLinearMap.lTensor G.Coord t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [p, mul_comm]
      | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
    rw [LinearMap.convMul_apply, e, ← G.point_mul, inv_mul_cancel, G.point_one]
    rfl
  have hr : p k * q = 1 := by
    apply WithConv.ext
    refine LinearMap.ext fun b ↦ ?_
    have e (t : G.Coord ⊗[ℂ] G.Coord) :
        LinearMap.mul' ℂ ℂ (TensorProduct.map (p k).ofConv q.ofConv t) =
          G.point k (LinearMap.mul' ℂ G.Coord ((HopfAlgebra.antipode ℂ).lTensor G.Coord t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [p, q]
      | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
    rw [LinearMap.convMul_apply, e, HopfAlgebra.mul_antipode_lTensor_comul_apply,
      AlgHom.commutes, LinearMap.convOne_apply]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv (left_inv_eq_right_inv hl hr)) a

/-- The finite part of a group representation.

Blueprint: harish_chandra.finite_vectors
-/
def finitePart (ρ : Representation ℂ K V) : Subrepresentation ρ := kFiniteVectors ρ

/-- The finite vectors in duality and induction form the same subrepresentation.

Blueprint: harish_chandra.finite_vectors
-/
theorem finitePart_eq_kFiniteVectors (ρ : Representation ℂ K V) :
    finitePart ρ = kFiniteVectors ρ := rfl

theorem locallyFinite_part (ρ : Representation ℂ K V) :
    IsLocallyFinite (finitePart ρ).toRepresentation := by
  rintro ⟨v, T, hv, hT⟩
  let i : T.toRepresentation.IntertwiningMap (finitePart ρ).toRepresentation :=
    ⟨Submodule.inclusion (fun _ h ↦ ⟨T, h, hT⟩), fun _ ↦ rfl⟩
  exact ⟨i.range _ _, ⟨⟨v, hv⟩, rfl⟩, Module.Finite.range i.toLinearMap⟩

/-- The contragredient group action on the finite part of the algebraic dual. -/
abbrev dual (ρ : Representation ℂ K V) := (finitePart ρ.dual).toRepresentation

/-- Any functional on a finite-dimensional subspace of the dual is evaluation
at a vector. Thus all matrix coefficients of the contragredient are regular. -/
theorem rational_dual (h : G.IsRational ρ) : G.IsRational (dual ρ) := by
  refine ⟨locallyFinite_part _, ?_⟩
  rintro ⟨f, T, hf, hT⟩ l
  let i : T.toSubmodule →ₗ[ℂ] (finitePart ρ.dual).toSubmodule :=
    Submodule.inclusion (fun _ h ↦ ⟨T, h, hT⟩)
  obtain ⟨v, hv⟩ := LinearMap.flip_surjective_iff₁.mpr T.toSubmodule.subtype_injective (l.comp i)
  obtain ⟨a, ha⟩ := h.2 v f
  refine ⟨HopfAlgebra.antipode ℂ a, fun k ↦ ?_⟩
  rw [← point_inv, ha]
  exact LinearMap.congr_fun hv (T.toRepresentation k ⟨f, hf⟩)

end Langlands.HarishChandra
