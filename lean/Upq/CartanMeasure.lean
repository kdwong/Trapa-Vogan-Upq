import Upq.CartanJacobian

/-! # Local finiteness and full support of the Cartan measure -/

noncomputable section
open MeasureTheory Finset Real Filter Topology
open scoped NNReal ENNReal
namespace Upq.Cartan
variable {d h r s : ℕ} {t : Cartan d}

private theorem ae_nonzero (f : Cartan d →ₗ[ℝ] ℝ) (x : Cartan d) (hx : f x ≠ 0) :
    ∀ᵐ t, f t ≠ 0 := by
  have h : LinearMap.ker f ≠ ⊤ := by
    intro he
    exact hx (show x ∈ LinearMap.ker f from by rw [he]; trivial)
  exact ae_iff.mpr (by
    simp only [ne_eq,not_not]
    exact Measure.addHaar_submodule volume _ h)

private theorem regular :
    ∀ᵐ t : Cartan d, (∀ i, t i ≠ 0) ∧ ∀ i j, j ≠ i → t i - t j ≠ 0 ∧ t i + t j ≠ 0 := by
  let L : Fin d → Cartan d →ₗ[ℝ] ℝ := fun i ↦ LinearMap.proj i
  let v : Fin d → Cartan d := fun i ↦ Pi.single i 1
  have hi (i) : L i (v i) = 1 := by simp [v,L]
  have hj (i j) (hn : j ≠ i) : L j (v i) = 0 := by simp [v,L,Pi.single_eq_of_ne hn]
  rw [eventually_and,ae_all_iff,ae_all_iff]
  refine ⟨fun i ↦ ae_nonzero (L i) (v i) (by rw [hi]; exact one_ne_zero),?_⟩
  intro i
  rw [ae_all_iff]
  intro j
  by_cases h : j = i
  · simp [h]
  simp only [h,ne_eq,not_false_eq_true,true_implies,eventually_and]
  exact ⟨ae_nonzero (L i - L j) (v i) (by simp [hi,hj i j h]),
    ae_nonzero (L i + L j) (v i) (by simp [hi,hj i j h])⟩

theorem jacobian_pos (h : ℕ) : ∀ᵐ t : Cartan d, 0 < jacobian h t := by
  filter_upwards [regular (d := d)] with t ht
  refine prod_pos fun i _ ↦ mul_pos (mul_pos ?_ (pow_pos ?_ _)) (prod_pos ?_)
  · exact abs_pos.mpr (sinh_eq_zero.not.mpr (mul_ne_zero (by norm_num) (ht.1 i)))
  · exact abs_pos.mpr (sinh_eq_zero.not.mpr (ht.1 i))
  intro j hj
  obtain ⟨h₁,h₂⟩ := ht.2 i j (mem_erase.mp hj).1
  exact mul_pos (abs_pos.mpr (sinh_eq_zero.not.mpr h₁)) (abs_pos.mpr (sinh_eq_zero.not.mpr h₂))

def density (h : ℕ) (t : Cartan d) := (jacobian h t).toNNReal

theorem density_measurable (h : ℕ) : Measurable (density (d := d) h) :=
  (jacobian_continuous h).measurable.real_toNNReal

theorem density_val (h : ℕ) (t : Cartan d) : (density h t : ℝ) = jacobian h t :=
  Real.coe_toNNReal _ (jacobian_nonneg _ _)

/-- Haar measure is normalized so that the Cartan integration formula
on the whole Cartan space uses this measure and probability on the compact factors. -/
def radial (d h : ℕ) : Measure (Cartan d) :=
  volume.withDensity fun t ↦ (density h t : ℝ≥0∞)

instance radial_finite (d h : ℕ) : IsLocallyFiniteMeasure (radial d h) := by
  constructor
  intro x
  refine ⟨Metric.closedBall x 1,Metric.closedBall_mem_nhds _ (by norm_num),?_⟩
  rw [radial,withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (jacobian_nonneg h))).mp
    ((jacobian_continuous h).continuousOn.integrableOn_compact (isCompact_closedBall x 1)).hasFiniteIntegral

instance radial_support (d h : ℕ) : (radial d h).IsOpenPosMeasure := by
  have ha : volume ≪ radial d h := by
    refine withDensity_absolutelyContinuous' (density_measurable h).coe_nnreal_ennreal.aemeasurable ?_
    filter_upwards [jacobian_pos (d := d) h] with x hx
    exact ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hx).ne'
  exact ⟨fun U hU hn h₀ ↦ (hU.measure_pos volume hn).ne' (ha h₀)⟩

end Upq.Cartan
end
