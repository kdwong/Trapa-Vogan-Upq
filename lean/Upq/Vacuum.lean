import Upq.PeakLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Cartan coordinates and the two-column vacuum coefficient -/

noncomputable section
open MeasureTheory Finset Filter Topology
namespace Upq

abbrev Cartan (d : ℕ) := Fin d → ℝ

namespace Cartan
variable {d : ℕ}

/-- One new column of each sign supplies the square of the vacuum
coefficient in each hyperbolic plane. -/
def weight (t : Cartan d) : ℝ := ∏ i, (Real.cosh (t i))⁻¹ ^ 2

theorem positive (t : Cartan d) : 0 < weight t :=
  prod_pos (fun _ _ ↦ pow_pos (inv_pos.mpr (Real.cosh_pos _)) _)

theorem factor_le (x : ℝ) : (Real.cosh x)⁻¹ ^ 2 ≤ 1 :=
  pow_le_one₀ (inv_pos.mpr (Real.cosh_pos x)).le (inv_le_one_of_one_le₀ (Real.one_le_cosh x))

theorem le_one (t : Cartan d) : weight t ≤ 1 :=
  prod_le_one (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ factor_le _)

theorem le_factor (t : Cartan d) (i : Fin d) :
    weight t ≤ (Real.cosh (t i))⁻¹ ^ 2 := by
  simpa only [weight, prod_singleton] using prod_le_prod_of_subset_of_le_one
    (f := fun i ↦ (Real.cosh (t i))⁻¹ ^ 2) (subset_univ {i})
    (fun _ _ ↦ sq_nonneg _) (fun _ _ _ ↦ factor_le _)

theorem continuous_weight : Continuous (weight (d := d)) := by
  apply continuous_finsetProd
  intro i _
  have hc : Continuous (fun t : Cartan d ↦ t i) := continuous_apply i
  exact ((Real.continuous_cosh.comp hc).inv₀
    (fun t ↦ (Real.cosh_pos (t i)).ne')).pow 2

theorem peak (μ : Measure (Cartan d)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    Peak μ weight := by
  refine ⟨continuous_weight.measurable, fun t ↦ (positive t).le, le_one, ?_⟩
  intro s _ hs
  have ho : IsOpen {x : Cartan d | s < weight x} := isOpen_lt continuous_const continuous_weight
  have hn : {x : Cartan d | s < weight x}.Nonempty :=
    ⟨0,by simpa [weight] using hs⟩
  exact ENNReal.toReal_pos (ho.measure_pos μ hn).ne' (measure_ne_top _ _)

theorem near {f : Cartan d → ℝ} (h : ContinuousAt f 0) : NearPeak weight f (f 0) := by
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousAt_iff.mp h ε hε
  have hd := inv_pos.mpr (Real.cosh_pos δ)
  have hi := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr hδ.ne')
  refine ⟨(Real.cosh δ)⁻¹ ^ 2,pow_pos hd _,pow_lt_one₀ hd.le hi (by norm_num),?_⟩
  intro t ht
  rw [← Real.dist_eq]
  apply le_of_lt
  apply hf
  rw [dist_zero_right, pi_norm_lt_iff hδ]
  intro i
  have hk := (sq_lt_sq₀ hd.le (inv_pos.mpr (Real.cosh_pos (t i))).le).mp
    (ht.trans_le (le_factor t i))
  have hl := Real.cosh_lt_cosh.mp ((inv_lt_inv₀ (Real.cosh_pos δ) (Real.cosh_pos _)).mp hk)
  simpa [Real.norm_eq_abs, abs_of_pos hδ] using hl

theorem limit (μ : Measure (Cartan d)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f : Cartan d → ℝ} (h : ContinuousAt f 0) (hi : Integrable f μ) :
    Tendsto (fun n : ℕ ↦ (∫ x, weight x ^ n * f x ∂μ) / Peak.massAt μ weight n)
      atTop (𝓝 (f 0)) :=
  (peak μ).tendsto_mean hi (near h)

end Cartan
end Upq
