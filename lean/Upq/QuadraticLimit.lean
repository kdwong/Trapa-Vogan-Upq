import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Stability of positive definiteness on a finite-dimensional space -/

noncomputable section
open Filter Topology Finset
namespace Upq

namespace Quadratic
variable {ι : Type} [Fintype ι]

def value (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * x j * A i j

theorem continuous_value :
    Continuous (fun z : (ι → ι → ℝ) × (ι → ℝ) ↦ value z.1 z.2) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have h (k : ι) : Continuous (fun z : (ι → ι → ℝ) × (ι → ℝ) ↦ z.2 k) :=
    (continuous_apply k).comp continuous_snd
  exact ((h i).mul (h j)).mul
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))

theorem scale (A : ι → ι → ℝ) (x : ι → ℝ) (r : ℝ) :
    value A (r • x) = r^2 * value A x := by
  simp only [value, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem positive_near {A : ι → ι → ℝ} (ha : ∀ x, x ≠ 0 → 0 < value A x) :
    ∀ᶠ B in 𝓝 A, ∀ x, x ≠ 0 → 0 < value B x := by
  let U := {z : (ι → ι → ℝ) × (ι → ℝ) | 0 < value z.1 z.2}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_value
  have hS : ({A} : Set (ι → ι → ℝ)) ×ˢ Metric.sphere (0 : ι → ℝ) 1 ⊆ U := by
    rintro ⟨C,x⟩ ⟨hc,hx⟩
    change C = A at hc
    subst C
    refine ha x ?_
    intro h
    simp [h] at hx
  obtain ⟨V,W,hv,_,hA,hw,he⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hu hS
  filter_upwards [hv.mem_nhds (hA (Set.mem_singleton A))] with B hb
  intro x hx
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    simp [norm_smul, hn]
  have h2 : 0 < value B (‖x‖⁻¹ • x) := he (show (B, ‖x‖⁻¹ • x) ∈ V ×ˢ W from ⟨hb, hw h1⟩)
  rw [scale] at h2
  exact pos_of_mul_pos_right h2 (sq_nonneg _)

end Quadratic
end Upq
