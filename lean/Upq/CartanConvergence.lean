import Upq.CartanMeasure
import Upq.CartanMajorant
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Absolute convergence in a uniform half-plane -/

noncomputable section
open MeasureTheory Finset Real Filter Topology
open scoped NNReal ENNReal
namespace Upq.Cartan
variable {d h r s : ℕ} {t : Cartan d}

/-- The source growth exponent is independent of both the rank
and the pair of vectors. The multiplicative constant may depend on both. -/
def majorizing (A : ℝ) (N : ℕ) (t : Cartan d) :=
  exp (A * radius t) * amplitude t ^ N

theorem integrable_majorizing (h : ℕ) {A : ℝ} {N : ℕ}
    (hne : A + 2*(2*(d:ℝ)+h-1) < N) :
    Integrable (majorizing A N) (radial d h) := by
  have hc : Continuous (majorizing (d := d) A N) := by
    unfold majorizing amplitude radius
    fun_prop (disch := exact fun _ ↦ (cosh_pos _).ne')
  rw [radial,integrable_withDensity_iff_integrable_smul (density_measurable h)]
  refine ((integrable_radius d (sub_pos.mpr hne)).const_mul (((2:ℝ)^d)^N)).mono'
    ((density_measurable h).smul hc.measurable).aestronglyMeasurable ?_
  apply ae_of_all
  intro t
  have hn : 0 ≤ majorizing A N t :=
    mul_nonneg (exp_pos _).le (pow_nonneg (amplitude_pos _).le _)
  rw [NNReal.smul_def,smul_eq_mul,density_val,Real.norm_of_nonneg
    (mul_nonneg (jacobian_nonneg _ _) hn)]
  simpa only [one_mul,majorizing] using majorant (A := A) t h N (C := 1) (by norm_num)

def excess (p q : ℕ) := p + q - 2 * min p q

theorem integral_range {p q r s : ℕ} {A : ℝ} (h : A + 2*((p:ℝ)+q-1) < (r:ℝ)+s) :
    Integrable (majorizing A (r+s)) (radial (min p q) (excess p q)) := by
  have he : 2*((min p q:ℕ) : ℝ) + excess p q = p + (q:ℝ) := by
    exact_mod_cast (show 2*min p q + excess p q = p+q by unfold excess; omega)
  apply integrable_majorizing
  rw [he,Nat.cast_add]
  exact h

/-- One bound works on every tower with the given source growth exponent. -/
theorem threshold (A : ℝ) (p q : ℕ) :
    ∃ N : ℕ, ∀ r s : ℕ, N ≤ r+s → A + 2*((p:ℝ)+q-1) < (r:ℝ)+s := by
  obtain ⟨N,hN⟩ := exists_nat_gt (A + 2*((p:ℝ)+q-1))
  exact ⟨N,fun r s h ↦ hN.trans_le (by exact_mod_cast h)⟩

end Upq.Cartan
end
