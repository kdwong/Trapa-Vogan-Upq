import Upq.CartanJacobian

/-! # An integrable majorant uniform in the choice of algebraic vectors -/

noncomputable section
open MeasureTheory Finset Real Filter Topology
open scoped NNReal ENNReal
namespace Upq.Cartan
variable {d h r s : ℕ} {t : Cartan d}

theorem integrable_decay {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ exp (-c * |x|)) := by
  have hp : IntegrableOn (fun x : ℝ ↦ exp (-c * |x|)) (Set.Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi
  have hn : IntegrableOn (fun x : ℝ ↦ exp (-c * |x|)) (Set.Iic (0:ℝ)) :=
    (integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos (show x ≤ 0 from hx),neg_mul_neg]) measurableSet_Iic
  simpa only [Set.Iic_union_Ioi,integrableOn_univ] using hn.union hp

theorem integrable_radius (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : Cartan d ↦ exp (-c * radius t)) := by
  simp only [radius,mul_sum,exp_sum]
  exact Integrable.fintype_prod (f := fun _ : Fin d ↦ fun x : ℝ ↦ exp (-c * |x|))
    (μ := fun _ ↦ volume) fun _ ↦ integrable_decay hc

/-- The modulus of the one-column vacuum coefficient. -/
def amplitude (t : Cartan d) := ∏ i, (cosh (t i))⁻¹

theorem amplitude_pos (t : Cartan d) : 0 < amplitude t :=
  prod_pos fun _ _ ↦ inv_pos.mpr (cosh_pos _)

theorem amplitude_sq (t : Cartan d) : amplitude t ^ 2 = weight t := by
  rw [amplitude,weight,← prod_pow]

theorem amplitude_bound (t : Cartan d) : amplitude t ≤ 2^d * exp (-radius t) := by
  have h (x : ℝ) : (cosh x)⁻¹ ≤ 2 * exp (-|x|) := by
    rw [← cosh_abs x,exp_neg,← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (cosh_pos _),
      cosh_eq]
    field_simp
    linarith [exp_pos (-|x|)]
  unfold amplitude
  refine (prod_le_prod (fun i _ ↦ (inv_pos.mpr (cosh_pos _)).le) (fun i _ ↦ h (t i))).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum,sum_neg_distrib]
  exact le_rfl

/-- Oscillator decay dominates both the Cartan density and the moderate
growth of the source. -/
theorem majorant (t : Cartan d) (h N : ℕ) {A C : ℝ} (hc : 0 ≤ C) :
    jacobian h t * (C * exp (A * radius t) * amplitude t ^ N) ≤
      C * (2^d)^N * exp (-((N:ℝ) - (A + 2*(2*d+h-1))) * radius t) := by
  have ha := amplitude_pos t
  have hb := mul_le_mul (jacobian_bound h t)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (amplitude_bound t) N) (by positivity :
      0 ≤ C * exp (A*radius t))) (by positivity) (by positivity)
  refine hb.trans (le_of_eq ?_)
  rw [mul_pow,← exp_nat_mul]
  have he : -((N:ℝ) - (A + 2*(2*d+h-1))) * radius t =
      2*(2*(d:ℝ)+h-1)*radius t + A * radius t + N * -radius t := by ring
  rw [he,exp_add,exp_add]
  ring

end Upq.Cartan
end
