import ClassicalFPP.RationalCompactForms
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

open WithConv Representation
open scoped MonoidAlgebra

namespace ClassicalFPP

/-- A finite-dimensional representation preserving a positive Hermitian form is semisimple. -/
theorem representation_semisimple_of_positive_invariant
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ K V) (p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : p.IsSymm)
    (hp : ∀ v, v ≠ 0 → 0 < (p v v).re)
    (hi : ∀ k v w, p (ρ k v) (ρ k w) = p v w) : IsSemisimpleRepresentation ρ := by
  let : InnerProductSpace.Core ℂ V := positiveHermitianCore p hs hp
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  refine ⟨fun S ↦ ?_⟩
  let U : Subrepresentation ρ := ⟨S.toSubmoduleᗮ, by
    intro k v hv
    apply (S.toSubmodule.mem_orthogonal _).mpr
    intro w hw
    have hz := (S.toSubmodule.mem_orthogonal v).mp hv (ρ k⁻¹ w)
      (S.apply_mem_toSubmodule k⁻¹ hw)
    have he : inner ℂ (ρ k (ρ k⁻¹ w)) (ρ k v) = inner ℂ (ρ k⁻¹ w) v := hi k _ _
    rw [Representation.self_inv_apply] at he
    exact he.trans hz⟩
  have h := S.toSubmodule.isCompl_orthogonal
  exact ⟨U, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective h.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective h.sup_eq_top)⟩

namespace RationalComodule

variable {K B V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hc : ∀ a : B, Continuous fun k ↦ (ε k).ofConv a)

include hc in
/-- Compact restriction is semisimple in finite dimension without coordinate separation. -/
theorem finite_restriction_semisimple_of_compactPoints [FiniteDimensional ℂ V]
    (c : TauCeti.Comodule ℂ B V) :
    IsSemisimpleRepresentation ((pointRepresentation c).comp ε) := by
  obtain ⟨p, hs, hi, hp⟩ := exists_positive_invariant_form_of_compactPoints ε hc c
  exact representation_semisimple_of_positive_invariant _ p hs hp hi

include hc in
/-- Every rational representation restricts semisimply to compact points, without a separation hypothesis. -/
theorem restriction_semisimple_of_compactPoints (c : TauCeti.Comodule ℂ B V) :
    IsSemisimpleRepresentation ((pointRepresentation c).comp ε) := by
  let := c
  let ρ : Representation ℂ K V := (pointRepresentation c).comp ε
  let 𝒮 := {S : TauCeti.Subcomodule ℂ B V // Module.Finite ℂ S.toSubmodule}
  let δ (S : 𝒮) : Representation ℂ K S.val := (pointRepresentation S.val.instComodule).comp ε
  let j (S : 𝒮) : IntertwiningMap (δ S) ρ :=
    ⟨S.val.subtype.toLinearMap, fun k ↦ LinearMap.ext fun w ↦
      (atPoint_natural (ε k).ofConv S.val.subtype.toLinearMap S.val.subtype.map_coact w).symm⟩
  let f (S : 𝒮) := IntertwiningMap.equivLinearMapAsModule (δ S) ρ (j S)
  let p (S : 𝒮) : Submodule ℂ[K] ρ.asModule := LinearMap.range (f S)
  have hp (S : 𝒮) : IsSemisimpleModule ℂ[K] (p S) := by
    let : Module.Finite ℂ S.val := S.property
    have hS := finite_restriction_semisimple_of_compactPoints ε hc S.val.instComodule
    let : IsSemisimpleModule ℂ[K] (δ S).asModule :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hS
    exact IsSemisimpleModule.range (f S)
  have hspan : (⨆ S : 𝒮, p S) = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    obtain ⟨S, hS, hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
      (R := ℂ) (C := B) (ρ.asModuleEquiv v)
    refine (le_iSup p ⟨S, hS⟩) ?_
    refine ⟨(δ ⟨S, hS⟩).asModuleEquiv.symm ⟨_, hv⟩, ?_⟩
    exact ρ.asModuleEquiv.symm_apply_apply v
  apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
  exact isSemisimpleModule_of_isSemisimpleModule_submodule' hp hspan

end RationalComodule
end ClassicalFPP
