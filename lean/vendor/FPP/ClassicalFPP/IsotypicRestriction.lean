import ClassicalFPP.CompactOrthogonality
import ClassicalFPP.FiniteIsotypicEvaluation
import ClassicalFPP.HermitianRestriction
import Mathlib.RepresentationTheory.Semisimple

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped MonoidAlgebra TensorProduct

namespace ClassicalFPP

variable {K F V : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V]
  (δ : Representation ℂ K F) (ρ : Representation ℂ K V)
  [IsIrreducible δ] [IsSemisimpleRepresentation ρ]

/-- A subrepresentation disjoint from a full isotypic space has no quotient of that type. -/
theorem intertwiner_eq_zero_of_disjoint_isotypic (C : Subrepresentation ρ)
    (hC : Disjoint C (isotypicSubrepresentation δ ρ))
    (f : C.toRepresentation.IntertwiningMap δ) : f = 0 := by
  let j : C.toRepresentation.IntertwiningMap ρ := ⟨C.toSubmodule.subtype, fun _ ↦ rfl⟩
  let J := IntertwiningMap.equivLinearMapAsModule _ _ j
  let : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  let : IsSemisimpleModule ℂ[K] C.toRepresentation.asModule :=
    IsSemisimpleModule.of_injective J (fun x y h ↦ Subtype.ext h)
  rcases IsIrreducible.surjective_or_eq_zero f with hf | hf
  · let L := IntertwiningMap.equivLinearMapAsModule _ _ f
    obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property L hf
      (LinearMap.id : δ.asModule →ₗ[ℂ[K]] δ.asModule)
    let t := (IntertwiningMap.equivLinearMapAsModule _ _).symm s
    have hz (u : F) : (j.comp t) u = 0 := by
      apply (disjoint_iff.mp hC : C ⊓ isotypicSubrepresentation δ ρ = ⊥).le
      exact ⟨(t u).property, ⟨(j.comp t) ⊗ₜ[ℂ] u, rfl⟩⟩
    have hu (u : F) : u = 0 := by
      have hsu := DFunLike.congr_fun hs u
      change f (t u) = u at hsu
      have ht : t u = 0 := Subtype.ext (hz u)
      simpa only [ht, map_zero] using hsu.symm
    exact IntertwiningMap.ext (LinearMap.ext fun v ↦ hu (f v))
  · exact hf

/-- A positive form on the fixed type gives orthogonality to every disjoint subrepresentation. -/
theorem disjoint_isotypic_pairing_zero [FiniteDimensional ℂ F]
    (p : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ u, u ≠ 0 → 0 < (p u u).re)
    (hpinv : ∀ k u v, p (δ k u) (δ k v) = p u v)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hinv : ∀ k u v, b (ρ k u) (ρ k v) = b u v)
    (C : Subrepresentation ρ) (hC : Disjoint C (isotypicSubrepresentation δ ρ))
    (v : C.toSubmodule) (x : V) (hx : x ∈ isotypic δ ρ) : b v x = 0 := by
  let : Subsingleton (C.toRepresentation.IntertwiningMap δ) :=
    ⟨fun f g ↦ (intertwiner_eq_zero_of_disjoint_isotypic δ ρ C hC f).trans
      (intertwiner_eq_zero_of_disjoint_isotypic δ ρ C hC g).symm⟩
  obtain ⟨t, rfl⟩ := hx
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, add_zero]
  | tmul f u =>
    let B : C.toSubmodule →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ :=
      (b.compl₂ f.toLinearMap).comp C.toSubmodule.subtype
    apply invariant_pairing_zero_of_positive_reference C.toRepresentation δ p hp hpos hpinv B
      (fun k v u ↦ ?_) v u
    change b (ρ k v.val) (f (δ k u)) = b v.val (f u)
    rw [f.isIntertwining, hinv]

/-- In a semisimple representation a nondegenerate invariant Hermitian form remains
nondegenerate on the full isotypic space of any finite-dimensional unitary type. -/
theorem isotypic_nondegenerate_of_positive_reference [FiniteDimensional ℂ F]
    (p : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (hp : p.IsSymm)
    (hpos : ∀ u, u ≠ 0 → 0 < (p u u).re)
    (hpinv : ∀ k u v, p (δ k u) (δ k v) = p u v)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate) (hs : b.IsSymm)
    (hinv : ∀ k u v, b (ρ k u) (ρ k v) = b u v) :
    (b.domRestrict₁₂ (isotypic δ ρ) (isotypic δ ρ)).Nondegenerate := by
  obtain ⟨C, hC⟩ := exists_isCompl (isotypicSubrepresentation δ ρ)
  have htop : isotypic δ ρ ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have hr : (b.domRestrict₁₂ (isotypic δ ρ) (isotypic δ ρ)).SeparatingRight := by
    intro x hx
    apply Subtype.ext
    apply hb.2 x.val
    intro v
    have hv : v ∈ isotypic δ ρ ⊔ C.toSubmodule := by rw [htop]; exact Submodule.mem_top
    obtain ⟨i, hi, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, LinearMap.add_apply]
    rw [show b i x.val = 0 from hx ⟨i, hi⟩,
      disjoint_isotypic_pairing_zero δ ρ p hp hpos hpinv b hinv C hC.disjoint.symm
        ⟨c, hc⟩ x.val x.property, add_zero]
  exact ⟨fun x hx ↦ hr x fun y ↦ (hs.domRestrict _).eq_iff.mp (hx y), hr⟩

end ClassicalFPP
