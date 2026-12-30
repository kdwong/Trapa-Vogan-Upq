import ClassicalFPP.SplitSymplecticRankOne
import ClassicalFPP.SplitSymplecticBranching

/-! Parameter bounds and detection in Propositions 4.5 and 4.10. -/

noncomputable section

namespace ClassicalFPP.SectionFour

/-- All end, plane, and fixed-line walls remain strictly below a moving
trivial line throughout the nonnegative deformation ray. -/
theorem moving_trivial_line_bounds {ℓ h x v : ℝ} {m k : ℕ} {t y : ℝ}
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hx : h ≤ x) (hv : 0 ≤ v)
    (hm : (m : ℝ) ≤ ℓ) (ht : |t| + ((k : ℝ) - 1) / 2 ≤ ℓ) (hy : |y| ≤ ℓ) :
    (m : ℝ) + 1 < x + v ∧
      ((k : ℝ) + 1) / 2 < x + v - t ∧
      ((k : ℝ) + 1) / 2 < x + v + t ∧
      1 < x + v - y ∧ 1 < x + v + y ∧ 0 < x + v := by
  obtain ⟨htl, htu⟩ := abs_le.mp (show |t| ≤ ℓ - ((k : ℝ) - 1) / 2 by linarith)
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The sum wall at one is avoided by every pair of moving lines. -/
theorem moving_line_sum_gt_one {ℓ h x y v : ℝ}
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hx : h ≤ x) (hy : h ≤ y) (hv : 0 ≤ v) :
    1 < (x + v) + (y + v) := by linarith

/-- The normalized scalar in Lemma 3.7 is analytic and nonzero strictly
above a nonnegative transition constant. -/
theorem transition_scalar_regular_ne_zero {u κ : ℝ} (hκ : 0 ≤ κ) (hu : κ < u) :
    AnalyticAt ℂ (fun z : ℂ ↦ (z - κ) / (z + κ)) (u : ℂ) ∧
      ((u : ℂ) - κ) / ((u : ℂ) + κ) ≠ 0 := by
  have hd : (u : ℂ) + κ ≠ 0 := by
    exact_mod_cast (show u + κ ≠ 0 by linarith)
  have hn : (u : ℂ) - κ ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hu))
  exact ⟨(analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hd,
    div_ne_zero hn hd⟩

/-- Opposite line parity makes the scalar detecting coefficient nonzero. -/
theorem trivial_line_detection_coefficient_ne_zero {A ξ : ℤ}
    (hparity : ξ % 2 ≠ A % 2) {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) :
    (2 : ℂ) * c * ((ξ : ℂ) - (A : ℂ)) * z ≠ 0 := by
  have hξ : ξ ≠ A := fun h ↦ hparity (congrArg (fun a : ℤ ↦ a % 2) h)
  have hd : (ξ : ℂ) - (A : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hξ
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hd) hz

/-- A nonzero Casimir-modified moving map detects one of the permitted
summands of a finite direct-sum decomposition. -/
theorem exists_detected_summand
    {I V W : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (P : I → Module.End ℂ V) (hP : ∑ i, P i = LinearMap.id)
    (T : V →ₗ[ℂ] W) (allowed : Set I)
    (hvanish : ∀ i, i ∉ allowed → T.comp (P i) = 0) (x : V) (hx : T x ≠ 0) :
    ∃ i ∈ allowed, T (P i x) ≠ 0 := by
  classical
  by_contra! h
  have hz (i : I) : T (P i x) = 0 := by
    by_cases hi : i ∈ allowed
    · exact h i hi
    · exact LinearMap.congr_fun (hvanish i hi) x
  have he : T x = ∑ i, T (P i x) := by
    rw [← map_sum]
    congr 1
    have hp := LinearMap.congr_fun hP x
    simpa only [LinearMap.sum_apply, LinearMap.id_apply] using hp.symm
  exact hx (by rw [he]; exact Finset.sum_eq_zero fun i _ ↦ hz i)

end ClassicalFPP.SectionFour
