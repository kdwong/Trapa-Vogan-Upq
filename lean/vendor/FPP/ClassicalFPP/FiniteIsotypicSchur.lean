import ClassicalFPP.SemisimpleIsotypicProjection
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace ClassicalFPP

section FiniteSubspace

variable {A V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V]
  [Module ℂ V] [Module A V] [IsScalarTower ℂ A V] [IsSimpleModule A V]

/-- A nonzero finite-dimensional subspace stable under all endomorphisms gives
the scalar conclusion of Schur's lemma on a possibly infinite-dimensional module. -/
theorem endomorphism_scalar_of_finite_stable_subspace
    (E : Submodule ℂ V) [FiniteDimensional ℂ E] (hE : E ≠ ⊥)
    (hstable : ∀ f : Module.End A V, ∀ v ∈ E, f v ∈ E) :
    ∀ f : Module.End A V, ∃ c : ℂ, ∀ v, f v = c • v := by
  let : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
  intro f
  let T := (f.restrictScalars ℂ).restrict (hstable f)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let g : Module.End A V := f - c • (1 : Module.End A V)
  have hg : g v.val = 0 := by
    change f v.val - c • v.val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val hv.apply_eq_smul)
  have hn : v.val ≠ 0 := fun hz => hv.2 (Subtype.ext hz)
  have hz : g = 0 := g.injective_or_eq_zero.resolve_left
    (fun h => hn (h (hg.trans g.map_zero.symm)))
  refine ⟨c, fun x => ?_⟩
  have h := LinearMap.congr_fun hz x
  change f x - c • x = 0 at h
  exact sub_eq_zero.mp h

end FiniteSubspace

section Isotypic

variable {R A M : Type*} [Ring R] [Ring A] [AddCommGroup M]
  [Module R M] [Module A M] [Module R A] [IsScalarTower R A M]
  [IsSemisimpleModule R M]

/-- An endomorphism of a first-factor submodule preserves its intersection with
each full compact isotypic component. -/
theorem isotypic_intersection_stable (S : isotypicComponents R M) (N : Submodule A M)
    (f : Module.End A N) (x : N) (hx : x.val ∈ S.val) : (f x).val ∈ S.val := by
  let i : N →ₗ[R] M := N.subtype.restrictScalars R
  obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property i Subtype.val_injective
    (i.comp (f.restrictScalars R))
  have h : g x.val = (f x).val := LinearMap.congr_fun hg x
  rw [← h]
  exact (Submodule.IsFullyInvariant.of_mem_isotypicComponents S.property) g hx

variable [Algebra ℂ R] [Algebra ℂ A] [Module ℂ M]
  [IsScalarTower ℂ R M] [IsScalarTower ℂ A M]

/-- Finite compact multiplicity supplies scalar endomorphisms of the simple
factor selected in the product argument of Corollary 10.2. -/
theorem endomorphism_scalar_of_finite_isotypic_intersection
    (S : isotypicComponents R M) (N : Submodule A M) [IsSimpleModule A N]
    [FiniteDimensional ℂ ((S.val.restrictScalars ℂ).comap (N.subtype.restrictScalars ℂ))]
    (hE : (S.val.restrictScalars ℂ).comap (N.subtype.restrictScalars ℂ) ≠ ⊥) :
    ∀ f : Module.End A N, ∃ c : ℂ, ∀ v, f v = c • v := by
  apply endomorphism_scalar_of_finite_stable_subspace
    ((S.val.restrictScalars ℂ).comap (N.subtype.restrictScalars ℂ)) hE
  intro f x hx
  exact isotypic_intersection_stable S N f x hx

end Isotypic

end ClassicalFPP
