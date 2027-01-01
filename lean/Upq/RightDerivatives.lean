import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # The integral of an infinitesimal right translate -/

noncomputable section
open MeasureTheory Set
namespace Upq.Cartan
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [SFinite μ] [μ.IsMulRightInvariant]

/-- The two integrability hypotheses concern the original matrix
coefficient and its Lie derivative. No bound on difference quotients is needed. -/
theorem integral_derivative {f g : G → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hc : Continuous g)
    {a : ℝ → G} (ha : Continuous a)
    (hd : ∀ x t, HasDerivAt (fun s ↦ f (x * a s)) (g (x * a t)) t) :
    ∫ x, g x ∂μ = 0 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hn : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hv : ν.real univ = 1 := by simp [Measure.real,ν,Real.volume_Ioc]
  have ht (b : G → ℂ) (hb : Integrable b μ) (t : ℝ) :
      Integrable (fun x ↦ b (x * a t)) μ :=
    ((measurePreserving_mul_right μ (a t)).integrable_comp hb.aestronglyMeasurable).mpr hb
  let F := fun (t : ℝ) (x : G) ↦ g (x * a t)
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    have hF : Continuous (Function.uncurry F) := hc.comp (continuous_snd.mul (ha.comp continuous_fst))
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (ht g hg),?_⟩
    have he (t : ℝ) : (∫ x, ‖g (x * a t)‖ ∂μ) = ∫ x, ‖g x‖ ∂μ :=
      integral_mul_right_eq_self (fun x ↦ ‖g x‖) _
    simp only [Function.uncurry,F,he]
    exact integrable_const _
  have he (x : G) : (∫ t, F t x ∂ν) = f (x * a 1) - f (x * a 0) := by
    rw [show ν = volume.restrict (Ioc 0 1) from rfl,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd x t)
      ((hc.comp (continuous_const.mul ha)).intervalIntegrable _ _)
  have h := integral_integral_swap hi
  have h₁ (t : ℝ) : (∫ x, F t x ∂μ) = ∫ x, g x ∂μ := integral_mul_right_eq_self g (a t)
  simp only [h₁,he,integral_const,hv,one_smul] at h
  rw [h,integral_sub (ht f hf 1) (ht f hf 0),integral_mul_right_eq_self f,
    integral_mul_right_eq_self f,sub_self]

end Upq.Cartan
end
