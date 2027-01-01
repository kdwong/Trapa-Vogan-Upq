import Upq.CartanPolar

/-! # The polar integration formula and the rank bound -/

noncomputable section
open ClassicalFPP MeasureTheory
namespace Upq.Cartan
variable {p q : ℕ}

namespace Polar
variable (P : Polar p q) {f : RealGroup p q → ℂ}

abbrev cartanMeasure (p q : ℕ) := radial (min p q) (excess p q)

include P in
theorem integrable {r s : ℕ} {A : ℝ} (hf : Continuous f)
    (h : A + 2*((p:ℝ)+q-1) < (r:ℝ)+s)
    (hb : ∃ C : ℝ, ∀ k l : Rotation p q, ∀ t,
      ‖f (k.val * P.a t * l.val)‖ ≤ C * majorizing A (r+s) t) : Integrable f P.haar := by
  obtain ⟨C,hC⟩ := hb
  have hm := (integral_range h).const_mul C
  have hi : Integrable (fun z : Cartan (min p q) × (Rotation p q × Rotation p q) ↦
      C * majorizing A (r+s) z.1)
      ((cartanMeasure p q).prod (P.angular.prod P.angular)) :=
    (measurePreserving_fst.integrable_comp hm.aestronglyMeasurable).mpr hm
  rw [← P.formula.integrable_comp hf.aestronglyMeasurable]
  exact hi.mono' (hf.aestronglyMeasurable.comp_measurePreserving P.formula)
    (ae_of_all _ fun z ↦ hC z.2.1 z.2.2 z.1)

theorem radial_integral (hf : Integrable f P.haar)
    (hk : ∀ k l : Rotation p q, ∀ t, f (k.val * P.a t * l.val) = f (P.a t)) :
    Integrable (fun t ↦ (f (P.a t)).re) (cartanMeasure p q) ∧
      (∫ x, f x ∂P.haar).re = ∫ t, (f (P.a t)).re ∂cartanMeasure p q := by
  have hi := (P.formula.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hi' : Integrable (fun z : Cartan (min p q) × (Rotation p q × Rotation p q) ↦ f (P.a z.1))
      ((cartanMeasure p q).prod (P.angular.prod P.angular)) := by
    simpa only [Function.comp_def,hk] using hi
  have ht : Integrable (fun t ↦ f (P.a t)) (cartanMeasure p q) := by
    have he := hi'.integral_prod_left
    simpa using he
  refine ⟨ht.re,?_⟩
  refine Eq.trans (congrArg Complex.re ?_) (integral_re ht).symm
  rw [← P.formula.map_eq,integral_map P.formula.measurable.aemeasurable
    (by rw [P.formula.map_eq]; exact hf.aestronglyMeasurable)]
  simp only [hk]
  simpa only [probReal_univ,one_smul] using
    integral_fun_fst (μ := cartanMeasure p q) (ν := P.angular.prod P.angular) (fun t ↦ f (P.a t))

end Polar
end Upq.Cartan
end
