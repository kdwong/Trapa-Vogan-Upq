import ClassicalFPP.FiniteIsotypicEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteCompactIntertwinerLifting
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold MonoidAlgebra TensorProduct

namespace ClassicalFPP

section Compact

variable {E H K U X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
  (τ : Representation ℂ K U) {π : Representation ℂ K X} {ρ : Representation ℂ K Y}
  {σ : Representation ℂ K Z}

/-- Taking intertwiners from a fixed representation preserves a short exact sequence
of compact-group representations with smooth locally finite middle term. -/
theorem compactGroupMultiplicity_exact (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (i : π.IntertwiningMap ρ) (q : ρ.IntertwiningMap σ)
    (hi : Function.Injective i) (h : Function.Exact i q) (hq : Function.Surjective q) :
    Function.Injective (IntertwiningMap.llcomp τ π ρ i) ∧
    Function.Exact (IntertwiningMap.llcomp τ π ρ i) (IntertwiningMap.llcomp τ ρ σ q) ∧
    Function.Surjective (IntertwiningMap.llcomp τ ρ σ q) := by
  let : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (isSemisimpleRepresentation_of_smoothLocallyFinite ρ hρ)
  refine ⟨fun f g e ↦ DFunLike.ext _ _ fun u ↦ hi (DFunLike.congr_fun e u), ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      let e := LinearEquiv.ofInjective i.toLinearMap hi
      have hr (u : U) : f u ∈ LinearMap.range i.toLinearMap :=
        (h (f u)).mp (DFunLike.congr_fun hf u)
      let g := e.symm.toLinearMap.comp (f.toLinearMap.codRestrict _ hr)
      have hg (u : U) : i (g u) = f u := congrArg Subtype.val (e.apply_symm_apply ⟨f u, hr u⟩)
      refine ⟨⟨g, fun k ↦ LinearMap.ext fun u ↦ hi ?_⟩, DFunLike.ext _ _ hg⟩
      change i (g (τ k u)) = i (π k (g u))
      rw [hg, i.isIntertwining, hg, f.isIntertwining]
    · rintro ⟨a, rfl⟩
      exact DFunLike.ext _ _ fun u ↦ (h _).mpr ⟨a u, rfl⟩
  · intro f
    let Q := IntertwiningMap.equivLinearMapAsModule ρ σ q
    let F := IntertwiningMap.equivLinearMapAsModule τ σ f
    obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property Q hq F
    exact ⟨(IntertwiningMap.equivLinearMapAsModule τ ρ).symm g,
      DFunLike.ext _ _ fun u ↦ LinearMap.congr_fun hg u⟩

/-- The full isotypic components of a smooth locally finite representation of the
whole compact group form an internal algebraic direct sum. -/
theorem compactGroup_isotypic_decomposition (hρ : IsSmoothLocallyFinite (I := I) ρ) :
    DirectSum.IsInternal (fun S : isotypicComponents ℂ[K] ρ.asModule ↦ S.val) := by
  let : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (isSemisimpleRepresentation_of_smoothLocallyFinite ρ hρ)
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents _ _))
    ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents _ _))

end Compact

variable {K U Y : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ K U)

/-- Tensor evaluation singles out the same component as the sum of all simple
submodules isomorphic to the given type. -/
theorem isotypicSubrepresentation_asSubmodule (ρ : Representation ℂ K Y)
    [Representation.IsIrreducible τ] :
    (isotypicSubrepresentation τ ρ).asSubmodule =
      isotypicComponent ℂ[K] ρ.asModule τ.asModule := by
  classical
  apply le_antisymm
  · rintro v ⟨t, rfl⟩
    change ρ.asModuleEquiv.symm (multiplicityEvaluation τ ρ t) ∈ _
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simpa only [map_add] using (isotypicComponent ℂ[K] ρ.asModule τ.asModule).add_mem ha hb
    | tmul f u =>
      apply (IntertwiningMap.equivLinearMapAsModule τ ρ f).le_comap_isotypicComponent τ.asModule
      rw [isotypicComponent_eq_top_iff.mpr (IsIsotypicOfType.of_isSimpleModule ℂ[K] τ.asModule)]
      trivial
  · apply sSup_le
    rintro S ⟨e⟩ v hv
    let f := (IntertwiningMap.equivLinearMapAsModule τ ρ).symm (S.subtype.comp e.symm.toLinearMap)
    exact ⟨f ⊗ₜ[ℂ] (τ.asModuleEquiv (e ⟨v, hv⟩)), congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩)⟩

end ClassicalFPP
