import Upq.Cuts

/-! # The sum of the positive coordinate changes -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

variable {p q : ℕ}

def gain (μ τ : UnitaryWeight p q) : ℝ := ∑ i, max (entry μ i - entry τ i) 0

theorem gain_nonneg (μ τ : UnitaryWeight p q) : 0 ≤ gain μ τ :=
  sum_nonneg (fun _ _ ↦ le_max_right _ _)

theorem gain_integral (μ τ : Dominant p q) : ∃ n : ℤ, gain μ.val τ.val = n := by
  choose x hx using entry_integral μ
  choose y hy using entry_integral τ
  refine ⟨∑ i, max (x i - y i) 0, ?_⟩
  simp only [gain, hx, hy, Int.cast_sum, Int.cast_max, Int.cast_zero, Int.cast_sub]

theorem gain_sub (μ τ : UnitaryWeight p q) : gain μ τ - gain τ μ = total μ - total τ := by
  unfold gain total
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [max_def]
  split_ifs <;> linarith

theorem gain_delta (μ τ : UnitaryWeight p q) : gain μ τ + gain τ μ = 2 * delta μ τ := by
  unfold gain delta
  rw [← sum_add_distrib, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem gain_eq_delta {μ τ : UnitaryWeight p q} (h : total μ = total τ) : gain μ τ = delta μ τ := by
  linarith [gain_delta μ τ, gain_sub μ τ]

theorem gain_transfer (τ : UnitaryWeight p q) {i j : Index p q} (hne : i ≠ j) :
    gain (transfer τ i j) τ = 1 ∧ gain τ (transfer τ i j) = 1 := by
  have h := (gain_eq_delta (total_transfer τ i j)).trans (delta_transfer τ hne)
  exact ⟨h, by linarith [gain_sub (transfer τ i j) τ, total_transfer τ i j]⟩

theorem gain_zero {μ τ : UnitaryWeight p q} (hg : gain μ τ = 0) (hl : gain τ μ = 0) :
    μ = τ := by
  have h (x y : UnitaryWeight p q) (he : gain x y = 0) (i) : entry x i ≤ entry y i := by
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ ↦
      le_max_right (entry x j - entry y j) 0)).mp he i (mem_univ _)
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hi)
  exact entry_injective (funext fun i ↦ le_antisymm (h _ _ hg i) (h _ _ hl i))

theorem transfer_of_gains {μ τ : Dominant p q} (hg : gain μ.val τ.val = 1)
    (hl : gain τ.val μ.val = 1) : ∃ i j, i ≠ j ∧ μ.val = transfer τ.val i j := by
  have ht : total μ.val = total τ.val := by linarith [gain_sub μ.val τ.val]
  exact transfer_of_delta_one μ τ ht ((gain_eq_delta ht).symm.trans hg)

theorem sumOn_le_gain (μ τ : UnitaryWeight p q) (S : Finset (Index p q)) :
    sumOn μ S - sumOn τ S ≤ gain μ τ := by
  unfold sumOn gain
  rw [← sum_sub_distrib]
  exact (sum_le_sum (fun i _ ↦ le_max_left (entry μ i - entry τ i) (0 : ℝ))).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ le_max_right _ _))

end Upq
