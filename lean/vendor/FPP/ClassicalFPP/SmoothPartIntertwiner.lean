import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinitePart

noncomputable section
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff
namespace ClassicalFPP

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- Restrict the given intertwiner to the smooth locally finite parts. -/
def smoothPartIntertwiner {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (I : ModelWithCorners ℝ E H) (f : ρ.IntertwiningMap τ) :
    (smoothLocallyFinitePart I ρ).toRepresentation.IntertwiningMap
      (smoothLocallyFinitePart I τ).toRepresentation :=
  ⟨(f.toLinearMap.comp (smoothLocallyFinitePart I ρ).toSubmodule.subtype).codRestrict _
    (fun v ↦ map_mem_smoothLocallyFinitePart f v.property),
    fun k ↦ by ext v; exact f.isIntertwining ρ τ k v.val⟩

end ClassicalFPP
