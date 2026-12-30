import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Concentration of powers in the integral of Section 3.5

The finite measure may include an initial integrable power of the
vacuum coefficient. No uniform bound on the remaining integrand is needed. -/

noncomputable section
open MeasureTheory Filter Topology
namespace Upq

variable {Ω : Type} [MeasurableSpace Ω]

structure Peak (μ : Measure Ω) (w : Ω → ℝ) : Prop where
  measurable : Measurable w
  nonneg : ∀ x, 0 ≤ w x
  le_one : ∀ x, w x ≤ 1
  mass : ∀ s : ℝ, 0 < s → s < 1 → 0 < μ.real {x | s < w x}

def NearPeak (w f : Ω → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ x, t < w x → |f x - c| ≤ ε

namespace Peak

variable {μ : Measure Ω} [IsFiniteMeasure μ] {w f : Ω → ℝ} {c : ℝ}
variable (h : Peak μ w)

def massAt (μ : Measure Ω) (w : Ω → ℝ) (n : ℕ) := ∫ x, w x ^ n ∂μ

include h in
theorem power_integrable (n : ℕ) : Integrable (fun x ↦ w x ^ n) μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono'
    (h.measurable.pow_const n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h.nonneg x) n)]
      exact pow_le_one₀ (h.nonneg x) (h.le_one x))

include h in
omit [IsFiniteMeasure μ] in
theorem weighted_integrable (n : ℕ) (hf : Integrable f μ) :
    Integrable (fun x ↦ w x ^ n * f x) μ :=
  hf.bdd_mul (c := 1) (h.measurable.pow_const n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h.nonneg x) n)]
      exact pow_le_one₀ (h.nonneg x) (h.le_one x))

include h in
theorem mass_lower (n : ℕ) {s : ℝ} (hs : 0 < s) :
    μ.real {x | s < w x} * s ^ n ≤ massAt μ w n := by
  let U := {x | s < w x}
  have hu : MeasurableSet U := measurableSet_lt measurable_const h.measurable
  have hp := h.power_integrable n
  calc
    _ = ∫ _ in U, s ^ n ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in U, w x ^ n ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hp.integrableOn hu
        fun x hx ↦ pow_le_pow_left₀ hs.le (le_of_lt hx) n
    _ ≤ _ := setIntegral_le_integral hp (Eventually.of_forall fun x ↦ pow_nonneg (h.nonneg x) n)

include h in
theorem mass_pos (n : ℕ) : 0 < massAt μ w n :=
  lt_of_lt_of_le (mul_pos (h.mass (1/2) (by norm_num) (by norm_num))
    (pow_pos (by norm_num) n)) (h.mass_lower n (by norm_num))

include h in
theorem error_bound (n : ℕ) (hf : Integrable f μ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hclose : ∀ x, t < w x → |f x - c| ≤ ε) :
    |(∫ x, w x ^ n * f x ∂μ) - massAt μ w n * c| ≤
      massAt μ w n * ε + t ^ n * ∫ x, |f x - c| ∂μ := by
  have hp := h.power_integrable n
  have hi : Integrable (fun x ↦ |f x - c|) μ := (hf.sub (integrable_const c)).abs
  unfold massAt
  rw [← integral_mul_const, ← integral_sub (h.weighted_integrable n hf) (hp.mul_const c),
    ← integral_mul_const, ← integral_const_mul, ← integral_add (hp.mul_const ε) (hi.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((h.weighted_integrable n hf).sub (hp.mul_const c)).abs
    ((hp.mul_const ε).add (hi.const_mul _)) ?_)
  intro x
  change |w x ^ n * f x - w x ^ n * c| ≤ w x ^ n * ε + t ^ n * |f x - c|
  have hw := pow_nonneg (h.nonneg x) n
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  rcases lt_or_ge t (w x) with hx|hx
  · exact (mul_le_mul_of_nonneg_left (hclose x hx) hw).trans
      (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le _) (abs_nonneg _)))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.nonneg x) hx _) (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg hw hε.le))

end Peak
end Upq
