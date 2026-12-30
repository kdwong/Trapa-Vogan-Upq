import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteVectors
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smooth and compact-finite induced functions

The space consists of smooth left-equivariant functions whose translates
under the specified compact subgroup lie in a finite-dimensional invariant
subspace. The left equivariance and right translation are Mathlib's existing
`Representation.coindV` and `Representation.coind`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

section Smooth

variable {EG HG G K B V : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [Monoid K] [Monoid B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
  (i : K →* G) (φ : B →* G) (σ : Representation ℂ B V)

/-- The compact-finite smooth vectors of the equivariant-function representation.

Blueprint: unitary_shimura.smooth_compact_realization
-/
def smoothFiniteCoinducedSubrepresentation :
    Subrepresentation ((Representation.coind φ σ).comp i) where
  toSubmodule :=
    { carrier := {f | ContMDiff IG 𝓘(ℝ, V) ∞ f.val ∧
        f ∈ kFiniteVectors ((Representation.coind φ σ).comp i)}
      zero_mem' := ⟨contMDiff_const, (kFiniteVectors _).toSubmodule.zero_mem⟩
      add_mem' := fun hf hg ↦
        ⟨hf.1.add hg.1, (kFiniteVectors _).toSubmodule.add_mem hf.2 hg.2⟩
      smul_mem' := fun c _ hf ↦
        ⟨((c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ).contMDiff.comp hf.1,
          (kFiniteVectors _).toSubmodule.smul_mem c hf.2⟩ }
  apply_mem_toSubmodule k f hf := by
    refine ⟨?_, (kFiniteVectors _).apply_mem_toSubmodule k hf.2⟩
    exact hf.1.comp (contMDiff_id.mul contMDiff_const)

end Smooth

end Langlands.RealCoveringGroups
