import Upq.Median
import Upq.Phi

/-! # Containment of the four partitions in Lemma 3.2 -/

noncomputable section
open ClassicalFPP Finset
namespace Upq
variable {p q r s : ℕ}

/-- Relative to the chosen determinant powers, every positive and negative
partition of x is contained in the corresponding partition of y. -/
def Contained (a b : ℤ) (x y : UnitaryWeight r s) : Prop :=
  ∀ i, max (entry x i - entry (vacuum r s a b) i) 0 ≤
      max (entry y i - entry (vacuum r s a b) i) 0 ∧
    min (entry y i - entry (vacuum r s a b) i) 0 ≤
      min (entry x i - entry (vacuum r s a b) i) 0

theorem Contained.between {a b : ℤ} {x y : UnitaryWeight r s} (h : Contained a b x y)
    (i : Index r s) :
    min (entry y i) (entry (vacuum r s a b) i) ≤ entry x i ∧
      entry x i ≤ max (entry y i) (entry (vacuum r s a b) i) := by
  obtain ⟨h₁,h₂⟩ := h i
  simp only [max_def, min_def] at *
  split_ifs at * <;> constructor <;> linarith

def positiveSite (hr : p + q ≤ r) (hs : p + q ≤ s) : Index p q → Index r s
  | .inl i => .inl (leftPlace (by omega) i)
  | .inr j => .inr (leftPlace (by omega) j)

def negativeSite (hr : p + q ≤ r) (hs : p + q ≤ s) : Index p q → Index r s
  | .inl i => .inr (rightPlace (by omega) i)
  | .inr j => .inl (rightPlace (by omega) j)

theorem positiveSite_injective (hr : p + q ≤ r) (hs : p + q ≤ s) :
    Function.Injective (positiveSite hr hs) := by
  rintro (i|i) (j|j) h <;> simp [positiveSite, Fin.ext_iff] at h ⊢ <;> assumption

theorem negativeSite_injective (hr : p + q ≤ r) (hs : p + q ≤ s) :
    Function.Injective (negativeSite hr hs) := by
  rintro (i|i) (j|j) h <;> simp [negativeSite, Fin.ext_iff] at h ⊢ <;> assumption

theorem phi_positive (hr : p + q ≤ r) (hs : p + q ≤ s) (a b : ℤ)
    (μ : UnitaryWeight p q) (i) :
    entry (phi r s a b μ) (positiveSite hr hs i) -
      entry (vacuum r s 0 (q - p)) (positiveSite hr hs i) =
    max (entry μ i - entry (vacuum p q a b) i) 0 := by
  cases i <;> simp only [positiveSite, entry_top, entry_bottom, phi, vacuum, splice,
    attachEnds_left hr, attachEnds_left (show q + p ≤ s by omega), Int.cast_zero, Int.cast_sub,
    Int.cast_natCast] <;> ring

theorem phi_negative (hr : p + q ≤ r) (hs : p + q ≤ s) (a b : ℤ)
    (μ : UnitaryWeight p q) (i) :
    entry (phi r s a b μ) (negativeSite hr hs i) -
      entry (vacuum r s 0 (q - p)) (negativeSite hr hs i) =
    min (entry μ i - entry (vacuum p q a b) i) 0 := by
  cases i <;> simp only [negativeSite, entry_top, entry_bottom, phi, vacuum, splice,
    attachEnds_right hr, attachEnds_right (show q + p ≤ s by omega), Int.cast_zero, Int.cast_sub,
    Int.cast_natCast] <;> ring

theorem partial_gain {μ τ : UnitaryWeight p q} {x y : UnitaryWeight r s}
    (e : Index p q → Index r s) (he : Function.Injective e)
    (h : ∀ i, max (entry μ i - entry τ i) 0 ≤ max (entry x (e i) - entry y (e i)) 0) :
    gain μ τ ≤ gain x y := by
  refine (sum_le_sum (fun i _ ↦ h i)).trans ?_
  rw [← sum_image he.injOn (f := fun j ↦ max (entry x j - entry y j) 0)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ le_max_right _ _)

private theorem pos_change {x y z : ℝ} (hy : 0 ≤ y)
    (hz : x ≤ max z 0) : max (x-y) 0 ≤ max (z-y) 0 := by
  simp only [max_def] at *
  split_ifs at * <;> linarith

private theorem neg_change {x y z : ℝ} (hy : y ≤ 0)
    (hz : min z 0 ≤ x) : max (y-x) 0 ≤ max (y-z) 0 := by
  simp only [max_def, min_def] at *
  split_ifs at * <;> linarith

/-- Each outward change from the intersection is bounded by the
corresponding change from Φτ to the proposed lifted type η. -/
theorem outward_gains (hr : p + q ≤ r) (hs : p + q ≤ s)
    {a b : ℤ} (τ θ : Dominant p q) {η : UnitaryWeight r s}
    (h : Contained 0 (q-p) (phi r s a b θ.val) η) :
    gain θ.val (intersection a b τ θ).val ≤ gain η (phi r s a b τ.val) ∧
    gain (intersection a b τ θ).val θ.val ≤ gain (phi r s a b τ.val) η := by
  constructor
  · apply partial_gain _ (positiveSite_injective hr hs)
    intro i
    have hi := (h (positiveSite hr hs i)).1
    rw [phi_positive, max_eq_left (le_max_right _ _)] at hi
    rw [entry_intersection, middle_out_up]
    have H := pos_change (le_max_right (entry τ.val i - entry (vacuum p q a b) i) _) hi
    rw [← phi_positive hr hs a b τ.val, sub_sub_sub_cancel_right, phi_positive] at H
    exact H
  · apply partial_gain _ (negativeSite_injective hr hs)
    intro i
    have hi := (h (negativeSite hr hs i)).2
    rw [phi_negative, min_eq_left (min_le_right _ _)] at hi
    rw [entry_intersection, middle_out_down]
    have H := neg_change (min_le_right (entry τ.val i -
      entry (vacuum p q a b) i) _) hi
    rw [← phi_negative hr hs a b τ.val, sub_sub_sub_cancel_right, phi_negative] at H
    exact H

end Upq
