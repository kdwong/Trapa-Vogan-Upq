import ClassicalFPP.SectionSixResidual
import ClassicalFPP.SectionFourDeformation

/-! Numerical local-degree and deformation assertions in Proposition 6.4.
The inequalities for actual compact restrictions are not assumed to follow
from these numerical assertions. -/

noncomputable section

namespace ClassicalFPP.SectionSix

/-- Every end, fixed-line, and plane threshold is avoided along the whole ray. -/
theorem moving_line_bounds {x z y l d v : ℝ}
    (hv : 0 ≤ v) (hx : d / 2 < x) (hz : 1 < x - z)
    (hy : (l + 1) / 2 < x - y) :
    d / 2 < x + v ∧ 1 < x + v - z ∧ (l + 1) / 2 < x + v - y := by
  constructor
  · linarith
  constructor <;> linarith

theorem moving_sum_bound {x y v : ℝ} (hv : 0 ≤ v) (hxy : 1 < x + y) :
    1 < (x + v) + (y + v) := by linarith

/-- Nonnegative fixed exponents allow the same estimates for both signs
of an exchange root. -/
theorem exchange_bounds_both_signs {x z y l v : ℝ}
    (hv : 0 ≤ v) (hz₀ : 0 ≤ z) (hy₀ : 0 ≤ y)
    (hz : 1 < x - z) (hy : (l + 1) / 2 < x - y) :
    1 < x + v - z ∧ 1 < x + v + z ∧
      (l + 1) / 2 < x + v - y ∧ (l + 1) / 2 < x + v + y := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The first-column weight estimate used in the local-degree argument.
The two subtractions are performed in the integers. -/
theorem local_degree_bound {t k l h excess : ℕ}
    (hweight : (t : ℤ) + (h + excess : ℕ) - k - l ≤
      1 + ((h : ℤ) + 1 - (if 0 < k then 1 else 0) - (if 0 < l then 1 else 0)) + excess) :
    (t : ℤ) ≤ k + l + 2 - (if 0 < k then 1 else 0) - (if 0 < l then 1 else 0) := by
  push_cast at hweight
  omega

theorem two_line_degree_bound {t k l : ℕ} (hk : k ≤ 1) (hl : l ≤ 1)
    (ht : (t : ℤ) ≤ k + l + 2 - (if 0 < k then 1 else 0) - (if 0 < l then 1 else 0)) :
    t ≤ 2 := by split_ifs at ht <;> omega

theorem line_plane_degree_bound {t k l : ℕ} (hk : k ≤ 1) (hl : 2 ≤ l)
    (ht : (t : ℤ) ≤ k + l + 2 - (if 0 < k then 1 else 0) - (if 0 < l then 1 else 0)) :
    t ≤ l + 1 := by split_ifs at ht <;> omega

theorem two_line_degrees {t k l : ℕ} (ht : t ≤ 2)
    (hpar : t % 2 = (k + l) % 2) :
    (((k + l) % 2 = 0) ∧ (t = 0 ∨ t = 2)) ∨ (((k + l) % 2 = 1) ∧ t = 1) := by omega

theorem line_plane_degrees {t l : ℕ} (hlow : l ≤ t) (hhigh : t ≤ l + 1) :
    t = l ∨ t = l + 1 := by omega

/-- The sphere-end scalar is analytic, nonzero, and negative beyond `d/2`. -/
theorem sphere_end_scalar {d x v : ℝ} (hd : 0 ≤ d) (hx : d / 2 < x) (hv : 0 ≤ v) :
    AnalyticAt ℂ (fun z : ℂ ↦ (((d / 2 : ℝ) : ℂ) - z) / (((d / 2 : ℝ) : ℂ) + z)) ((x + v : ℝ) : ℂ) ∧
      (((d / 2 : ℝ) : ℂ) - (x + v : ℝ)) / (((d / 2 : ℝ) : ℂ) + (x + v : ℝ)) ≠ 0 ∧
      (d / 2 - (x + v)) / (d / 2 + (x + v)) < 0 := by
  have hd' : d / 2 + (x + v) > 0 := by linarith
  have hn' : d / 2 - (x + v) < 0 := by linarith
  have hdC : ((d / 2 : ℝ) : ℂ) + ((x + v : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hd')
  have hnC : ((d / 2 : ℝ) : ℂ) - ((x + v : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_lt hn')
  exact ⟨(analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id) hdC,
    div_ne_zero hnC hdC, div_neg_of_neg_of_pos hn' hd'⟩

/-- A zero moving exponent excludes every fixed line, every discrete
plane, and every positive residual dimension difference. -/
theorem moving_zero_constraints {d z y l : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hl : 2 ≤ l) :
    (¬ (0 < d ∧ d / 2 < 0)) ∧ ¬ (1 < 0 - z) ∧ ¬ ((l + 1) / 2 < 0 - y) := by
  constructor
  · rintro ⟨_, h⟩; linarith
  constructor <;> intro h <;> linarith

/-- A moving zero is the unique zero exponent, and is on no type D
sum or difference root hyperplane when all other exponents are positive. -/
theorem zero_off_typeD_hyperplanes {I : Type*} (x : I → ℝ) (i : I)
    (hi : x i = 0) (hx : ∀ j, j ≠ i → 1 < x i + x j) :
    ∀ j, j ≠ i → x i - x j ≠ 0 ∧ x i + x j ≠ 0 := by
  intro j hj
  have h := hx j hj
  constructor <;> rw [hi] at * <;> linarith

end ClassicalFPP.SectionSix
