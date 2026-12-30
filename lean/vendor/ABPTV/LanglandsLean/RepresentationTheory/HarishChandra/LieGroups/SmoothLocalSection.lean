import LieGroups.Manifold.SubmersionDifferential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! # Smooth local sections of a submersion -/

open Filter
open scoped ContDiff Manifold Topology

namespace Langlands.HarishChandra

variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [TopologicalSpace N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [ChartedSpace H M] [ChartedSpace H' N] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- A surjective differential admits a smooth local section through the given point.

Blueprint: harish_chandra.smooth_local_section
-/
theorem local_section_of_surjective_mfderiv {f : M → N} {x : M} (hf : ContMDiffAt I J ∞ f x)
    (h : Function.Surjective (mfderiv I J f x)) :
    ∃ s : N → M, s (f x) = x ∧ ContMDiffAt J I ∞ s (f x) ∧ (f ∘ s) =ᶠ[𝓝 (f x)] id := by
  let a := extChartAt I x
  let b := extChartAt J (f x)
  let g := b ∘ f ∘ a.symm
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hr := range_mem_nhds_isInteriorPoint hx
  have ha : a.target ∈ 𝓝 (a x) := mem_interior_iff_mem_nhds.mp
    (ModelWithCorners.isInteriorPoint_iff.mp hx)
  have hg : ContDiffAt ℝ ∞ g (a x) := (contMDiffAt_iff.mp hf).2.contDiffAt hr
  have hd : Function.Surjective (fderiv ℝ g (a x)) := by
    classical
    have h' : Function.Surjective
        (if MDifferentiableAt I J f x then fderivWithin ℝ g (Set.range I) (a x) else 0 :
          E →L[ℝ] F) := h
    rwa [if_pos (hf.mdifferentiableAt (by simp)),fderivWithin_of_mem_nhds hr] at h'
  obtain ⟨u,h₀,hu,he⟩ := LieGroups.Manifold.exists_contDiffAt_localSection_of_surjective
    hg (hg.differentiableAt (by simp)).hasFDerivAt (by simp) hd
  have heq : g (a x) = b (f x) := by simp [g,a]
  rw [heq] at h₀ hu he
  have hi : ContMDiffAt 𝓘(ℝ,E) I ∞ a.symm (a x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ha
  have hb : ContMDiffAt J 𝓘(ℝ,F) ∞ b (f x) := contMDiffAt_extChartAt
  let s := a.symm ∘ u ∘ b
  have hs : ContMDiffAt J I ∞ s (f x) :=
    hi.comp_of_eq (hu.contMDiffAt.comp _ hb) h₀
  have hs₀ : s (f x) = x := by simp [s,h₀,a]
  refine ⟨s,hs₀,hs,?_⟩
  have hsrc : b.source ∈ 𝓝 (f x) :=
    (isOpen_extChartAt_source (I := J) _).mem_nhds (mem_extChartAt_source _)
  have ht : Tendsto (f ∘ s) (𝓝 (f x)) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.comp (by simpa only [hs₀] using hs.continuousAt.tendsto)
  filter_upwards [hsrc, ht hsrc, hb.continuousAt.eventually he] with y hy hy' ey
  exact b.injOn hy' hy ey

end Langlands.HarishChandra
