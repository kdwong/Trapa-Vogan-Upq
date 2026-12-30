import Upq.Concentration
import Mathlib.Tactic.Ring

/-! # The normalized Cartan integrals tend to the value at the origin -/

noncomputable section
open MeasureTheory Filter Topology
namespace Upq.Peak

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {w f : Ω → ℝ} {c : ℝ}

theorem power_ratio {t s A B ε : ℝ} (ht : 0 < t) (hs : t < s) (hA : 0 < A)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, t^n * B < A * s^n * ε := by
  have hs0 := ht.trans hs
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg ht.le hs0.le) ((div_lt_one hs0).mpr hs)).mul_const B
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos hA hε))] with n hn
  change (t / s)^n * B < A * ε at hn
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hs0 _)] at hn
  exact hn.trans_eq (by ring)

theorem tendsto_mean (h : Peak μ w) (hf : Integrable f μ) (hc : NearPeak w f c) :
    Tendsto (fun n : ℕ ↦ (∫ x, w x ^ n * f x ∂μ) / massAt μ w n) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨t,ht,ht',hclose⟩ := hc _ hhalf
  obtain ⟨s,hs,hs'⟩ := exists_between ht'
  have hs0 := ht.trans hs
  filter_upwards [power_ratio (B := ∫ x, |f x - c| ∂μ) ht hs (h.mass s hs0 hs') hhalf]
    with n hn
  have hm := h.mass_pos n
  rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm, div_lt_iff₀ hm]
  apply lt_of_le_of_lt (h.error_bound n hf hhalf ht hclose)
  have htiny := hn.trans_le (mul_le_mul_of_nonneg_right (h.mass_lower n hs0) hhalf.le)
  linarith

end Upq.Peak
