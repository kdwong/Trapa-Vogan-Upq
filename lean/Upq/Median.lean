import Upq.Gain
import Upq.Degree

/-! # The intersection of the positive and negative diagrams

Clipping a coordinate y to the interval between x and c gives the
coordinatewise intersection of the diagrams relative to c. -/

noncomputable section
open ClassicalFPP Finset
namespace Upq
variable {p q : ℕ}

def middle (x y c : ℝ) : ℝ := max (min x c) (min y (max x c))

theorem middle_mono {x x' y y' c : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    middle x y c ≤ middle x' y' c :=
  max_le_max (min_le_min hx le_rfl) (min_le_min hy (max_le_max hx le_rfl))

theorem middle_integral {x y : ℝ} (hx : ∃ a : ℤ, x = a) (hy : ∃ b : ℤ, y = b) (c : ℤ) :
    ∃ n : ℤ, middle x y c = n := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨max (min a c) (min b (max a c)), by simp [middle]⟩

theorem middle_between (x y c : ℝ) :
    min x y ≤ middle x y c ∧ middle x y c ≤ max x y := by
  unfold middle
  constructor
  · exact (le_min (min_le_right x y) ((min_le_left x y).trans (le_max_left x c))).trans (le_max_right _ _)
  · exact max_le ((min_le_left _ _).trans (le_max_left _ _))
      ((min_le_left _ _).trans (le_max_right _ _))

theorem middle_gain (x y c : ℝ) : max (x - y) 0 =
    max (x - middle x y c) 0 + max (middle x y c - y) 0 := by
  obtain ⟨h₁, h₂⟩ := middle_between x y c
  rcases le_total x y with h | h
  · rw [min_eq_left h] at h₁
    rw [max_eq_right h] at h₂
    rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h₁),
      max_eq_right (sub_nonpos.mpr h₂), add_zero]
  · rw [min_eq_right h] at h₁
    rw [max_eq_left h] at h₂
    rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h₂),
      max_eq_left (sub_nonneg.mpr h₁)]
    ring

theorem middle_out_up (x y c : ℝ) :
    max (y - middle x y c) 0 = max (max (y - c) 0 - max (x - c) 0) 0 := by
  simp only [middle, min_def, max_def]
  split_ifs <;> linarith

theorem middle_out_down (x y c : ℝ) :
    max (middle x y c - y) 0 = max (min (x - c) 0 - min (y - c) 0) 0 := by
  simp only [middle, min_def, max_def]
  split_ifs <;> linarith

def intersection (a b : ℤ) (τ θ : Dominant p q) : Dominant p q :=
  ⟨⟨fun i ↦ middle (τ.val.top i) (θ.val.top i) a,
    fun j ↦ middle (τ.val.bottom j) (θ.val.bottom j) b⟩,
    fun _ _ h ↦ middle_mono (τ.property.1 h) (θ.property.1 h),
    fun _ _ h ↦ middle_mono (τ.property.2.1 h) (θ.property.2.1 h),
    fun i ↦ middle_integral (τ.property.2.2.1 i) (θ.property.2.2.1 i) a,
    fun j ↦ middle_integral (τ.property.2.2.2 j) (θ.property.2.2.2 j) b⟩

theorem entry_intersection (a b : ℤ) (τ θ : Dominant p q) (i : Index p q) :
    entry (intersection a b τ θ).val i = middle (entry τ.val i) (entry θ.val i)
      (entry (vacuum p q a b) i) := by cases i <;> rfl

theorem gain_intersection (a b : ℤ) (τ θ : Dominant p q) :
    gain τ.val θ.val = gain τ.val (intersection a b τ θ).val +
      gain (intersection a b τ θ).val θ.val := by
  unfold gain
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [entry_intersection, middle_gain]

theorem intersection_deficit {a b : ℤ} {S : Finset (Index p q)} {τ : Dominant p q}
    (h : Separates τ.val S a b) (θ : Dominant p q) :
    sumOn τ.val S - sumOn (intersection a b τ θ).val S =
      gain τ.val (intersection a b τ θ).val := by
  unfold sumOn gain
  rw [← sum_sub_distrib]
  apply sum_subset_zero_on_sdiff (subset_univ S)
  · intro i hi
    rw [entry_intersection]
    have hc := h.2 i (mem_sdiff.mp hi).2
    apply max_eq_right
    exact sub_nonpos.mpr ((min_eq_left hc).symm.le.trans (le_max_left _ _))
  · intro i hi
    rw [entry_intersection]
    have hc := h.1 i hi
    symm
    apply max_eq_left
    apply sub_nonneg.mpr
    unfold middle
    exact max_le (min_le_left _ _) ((min_le_right _ _).trans (max_eq_left hc).le)

end Upq
