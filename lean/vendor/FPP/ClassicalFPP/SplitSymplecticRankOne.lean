import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneFourierScalars
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Analytic.Constructions

noncomputable section

open Langlands.RealCoveringGroups Real MeasureTheory

namespace ClassicalFPP

private theorem centeredSineKernelMoment_one_pos {s : ℝ} (hs : 0 < s) :
    0 < (centeredSineKernelMoment s 1).re := by
  let f (t : ℝ) : ℂ := ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
    Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I)
  have hf : IntervalIntegrable f volume 0 π :=
    (intervalIntegrable_realSineKernel hs).mul_continuousOn
      (show Continuous (fun t : ℝ ↦ Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I)) by
        fun_prop).continuousOn
  have h : centeredSineKernelMoment s 1 = ∫ t in (0 : ℝ)..π, f t := by
    simp only [centeredSineKernelMoment, one_mul, f]
  rw [h]
  change 0 < RCLike.re (∫ t in (0 : ℝ)..π, f t)
  rw [← intervalIntegral.intervalIntegral_re hf]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩ _ pi_pos
  intro t ht
  change 0 < (f t).re
  simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re, cos_sub_pi_div_two]
  exact mul_pos (rpow_pos_of_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2) _)
    (sin_pos_of_pos_of_lt_pi ht.1 ht.2)

/-- At absolute circle weight one, the uncentered moments on the two
opposite weights are nonzero and differ by a sign. -/
theorem firstOdd_rankOne_fourier_moments {s : ℝ} (hs : 0 < s) :
    realSineKernelFourierMoment s 1 ≠ 0 ∧
      realSineKernelFourierMoment s (-1) = -realSineKernelFourierMoment s 1 := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have h := centeredSineKernelMoment_one_pos hs
    rw [centeredSineKernelMoment_eq, hz, mul_zero, Complex.zero_re] at h
    exact (lt_irrefl _ h)
  · have h := centeredSineKernelMoment_neg s 1
    rw [centeredSineKernelMoment_eq s (-1), centeredSineKernelMoment_eq s 1] at h
    simp only [neg_neg, one_mul, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, ← neg_div, Complex.exp_pi_div_two_mul_I,
      Complex.exp_neg_pi_div_two_mul_I] at h
    exact mul_left_cancel₀ Complex.I_ne_zero (h.trans (by ring))

/-- The normalized compact integral is a fixed injection on maps from the
sum of the two circle-weight spaces of weights (1) and (-1). Its constant
continuation gives a regular injective value also at coincident parameters. -/
theorem firstOdd_rankOne_normalized_integral
    {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (r : ℝ → K) (μ : Representation ℂ K V)
    (hμ : ∀ v : V, ∃ x y : V, v = x + y ∧
      (∀ t : ℝ, μ (r t) x = Complex.exp ((t : ℂ) * Complex.I) • x) ∧
      (∀ t : ℝ, μ (r t) y = Complex.exp ((-(t : ℂ)) * Complex.I) • y)) :
    ∃ A : Module.End ℂ (V →ₗ[ℂ] W), Function.Injective A ∧
      ∀ (s : ℝ), 0 < s → ∀ (φ : V →ₗ[ℂ] W) (v : V),
        A φ v = (realSineKernelFourierMoment s 1)⁻¹ •
          (∫ t in (0 : ℝ)..π, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • φ (μ (r t) v)) := by
  let a := r (π / 2)
  let A : Module.End ℂ (V →ₗ[ℂ] W) := (-Complex.I) • LinearMap.lcomp ℂ W (μ a)
  refine ⟨A, ?_, ?_⟩
  · intro f g h
    ext v
    have ha : μ a (μ a⁻¹ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have he := congrArg (fun F : V →ₗ[ℂ] W ↦ F (μ a⁻¹ v)) h
    change (-Complex.I) • f (μ a (μ a⁻¹ v)) = (-Complex.I) • g (μ a (μ a⁻¹ v)) at he
    rw [ha] at he
    simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using
      congrArg (fun w : W ↦ Complex.I • w) he
  · intro s hs φ v
    obtain ⟨x, y, rfl, hx, hy⟩ := hμ v
    obtain ⟨hm, hn⟩ := firstOdd_rankOne_fourier_moments hs
    let F (w : V) (t : ℝ) : W := ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • φ (μ (r t) w)
    have hF (w : V) (k : ℝ)
        (h : ∀ t : ℝ, μ (r t) w = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • w) :
        IntervalIntegrable (F w) volume 0 π ∧
          (∫ t in (0 : ℝ)..π, F w t) = realSineKernelFourierMoment s k • φ w := by
      simp only [F, h, map_smul, smul_smul]
      refine ⟨((intervalIntegrable_realSineKernel hs).mul_continuousOn
        (show Continuous (fun t : ℝ ↦ Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) by
          fun_prop).continuousOn).smul_continuousOn continuous_const.continuousOn, ?_⟩
      rw [intervalIntegral.integral_smul_const]
      rfl
    obtain ⟨hi, hx'⟩ := hF x 1 (by simpa only [one_mul] using hx)
    obtain ⟨hj, hy'⟩ := hF y (-1) (by simpa only [neg_one_mul, Complex.ofReal_neg] using hy)
    have hadd : (∫ t in (0 : ℝ)..π, F (x + y) t) =
        realSineKernelFourierMoment s 1 • φ x + realSineKernelFourierMoment s (-1) • φ y := by
      have h : F (x + y) = F x + F y := funext fun t ↦ by simp only [F, map_add, smul_add, Pi.add_apply]
      rw [h]
      change (∫ t in (0 : ℝ)..π, F x t + F y t) = _
      rw [intervalIntegral.integral_add hi hj, hx', hy']
    have hax : μ a x = Complex.I • x := by
      simpa only [a, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] using hx (π / 2)
    have hay : μ a y = (-Complex.I) • y := by
      simpa only [a, Complex.ofReal_div, Complex.ofReal_ofNat, ← neg_div, Complex.exp_neg_pi_div_two_mul_I]
        using hy (π / 2)
    change (-Complex.I) • φ (μ a (x + y)) = (realSineKernelFourierMoment s 1)⁻¹ •
      (∫ t in (0 : ℝ)..π, F (x + y) t)
    rw [hadd, hn]
    simp only [map_add, hax, hay, map_smul, smul_add, smul_smul, neg_mul, mul_neg,
      Complex.I_mul_I, neg_neg, inv_mul_cancel₀ hm, one_smul]


/-- The normalized degree-two scalar is regular on the nonnegative real
axis and is nonzero away from the single wall at one. -/
theorem even_degreeTwo_rankOne_regular_ne_zero {u : ℝ} (hu : 0 ≤ u) (hw : u ≠ 1) :
    AnalyticAt ℂ (fun z : ℂ ↦ rankOneScalarProduct 1 z 1) (u : ℂ) ∧
      rankOneScalarProduct (1 : ℂ) (u : ℂ) 1 ≠ 0 := by
  have hf : (fun z : ℂ ↦ rankOneScalarProduct 1 z 1) = fun z ↦ (1 - z) / (1 + z) :=
    by funext z; simp [rankOneScalarProduct]
  have hd : (1 : ℂ) + (u : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + u ≠ 0 by linarith)
  have hn : (1 : ℂ) - (u : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr hw.symm)
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id) hd
  · simpa [rankOneScalarProduct] using div_ne_zero hn hd
end ClassicalFPP
