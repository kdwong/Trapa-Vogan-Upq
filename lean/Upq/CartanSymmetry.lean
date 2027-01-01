import Upq.CartanRotations

/-! # Symmetries of the angular and radial factors -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

open MeasureTheory
open scoped ENNReal

theorem jacobian_neg (d h : ℕ) (t : Cartan d) :
    jacobian h (-t) = jacobian h t := by
  have hs (x y : ℝ) : -x - -y = -(x-y) := by ring
  unfold jacobian
  simp only [Pi.neg_apply,mul_neg,hs,← neg_add,Real.sinh_neg,abs_neg]

theorem preserve_radial (d h : ℕ) : MeasurePreserving Neg.neg (radial d h) (radial d h) := by
  refine ⟨measurable_neg,?_⟩
  let w : Cartan d → ℝ≥0∞ := fun t ↦ density h t
  have hw : Measurable w := (density_measurable h).coe_nnreal_ennreal
  ext1 S hS
  rw [Measure.map_apply measurable_neg hS,radial,withDensity_apply _ (measurable_neg hS),
    withDensity_apply _ hS,← lintegral_indicator (measurable_neg hS),← lintegral_indicator hS]
  refine Eq.trans ?_ ((Measure.measurePreserving_neg (volume : Measure (Cartan d))).lintegral_comp
    (hw.indicator hS))
  apply lintegral_congr
  intro t
  have he : w (-t) = w t := by simp [w,density,jacobian_neg]
  change (Neg.neg ⁻¹' S).indicator w t = S.indicator w (-t)
  simp [Set.indicator,he]

theorem preserve_angles (p q : ℕ) :
    let μ := (probability p q).prod (probability p q)
    MeasurePreserving (fun z : ↥(rotations p q) × ↥(rotations p q) ↦ (z.2⁻¹,z.1⁻¹)) μ μ :=
  ((Measure.measurePreserving_inv (probability p q)).prod
    (Measure.measurePreserving_inv (probability p q))).comp Measure.measurePreserving_swap

end Upq.Cartan
end
