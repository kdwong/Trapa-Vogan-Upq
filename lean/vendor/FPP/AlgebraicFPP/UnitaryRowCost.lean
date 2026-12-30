import ClassicalFPP.UnitaryBlockData

/-! A trace bound for the compact norm of a single row. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP
namespace UnitaryWeight

private theorem gap_product {a b x : ℝ} (hab : a - 1 ≤ b ∧ b ≤ a + 1)
    (ha : ∃ j : ℤ, a = j) (hx : ∃ j : ℤ, x = j) :
    0 ≤ (x - a) * (x - b) := by
  obtain ⟨j, rfl⟩ := ha
  obtain ⟨i, rfl⟩ := hx
  rcases lt_trichotomy i j with h|h|h
  · have h' : (i : ℝ) ≤ (j : ℝ) - 1 := by exact_mod_cast (show i ≤ j - 1 by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hab.1])
  · simp [h]
  · have h' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j + 1 ≤ i by omega)
    exact mul_nonneg (by linarith) (by linarith [hab.2])

/-- Pairing a decreasing row with twice the compact half-sum is nonnegative.
Subtracting a constant from the row does not affect the assertion. -/
theorem compact_pairing {n : ℕ} (x : Fin n → ℝ) (hx : Antitone x) (a : ℝ) :
    0 ≤ ∑ i, (x i - a) * ((n : ℝ) - 1 - 2 * (i.val : ℝ)) := by
  let f (i : Fin n) := (x i - a) * ((n : ℝ) - 1 - 2 * (i.val : ℝ))
  have hi (i : Fin n) : 0 ≤ f i + f i.rev := by
    have hr : i.rev.val + 1 + i.val = n := by rw [Fin.val_rev]; omega
    have hr' : (i.rev.val : ℝ) + 1 + (i.val : ℝ) = n := by exact_mod_cast hr
    have hp : 0 ≤ (x i - x i.rev) * ((i.rev.val : ℝ) - (i.val : ℝ)) := by
      rcases le_total i i.rev with h|h
      · exact mul_nonneg (sub_nonneg.mpr (hx h))
          (sub_nonneg.mpr (Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp h)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx h))
          (sub_nonpos.mpr (Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp h)))
    have he : f i + f i.rev = (x i - x i.rev) * ((i.rev.val : ℝ) - (i.val : ℝ)) := by
      unfold f
      rw [← hr']
      ring
    rw [he]
    exact hp
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hi i)
  rw [Finset.sum_add_distrib] at h
  let e : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have he : (∑ i : Fin n, f i.rev) = ∑ i, f i := Equiv.sum_comp e f
  rw [he] at h
  exact nonneg_of_mul_nonneg_left (by rwa [mul_two]) (by norm_num : (0 : ℝ) < 2)

/-- The excess over the scalar row is bounded below by a linear
function of the trace. The bound allows either row to be empty. -/
theorem row_cost {n : ℕ} (x : Fin n → ℝ) (hx : Antitone x)
    (hxi : ∀ i, ∃ j : ℤ, x i = j) (a b : ℝ)
    (ha : ∀ _ : Fin n, ∃ j : ℤ, a = j) (hab : a - 1 ≤ b ∧ b ≤ a + 1) :
    (∑ i : Fin n, (a + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2) +
        (a + b) * ((∑ i, x i) - n * a) ≤
      ∑ i, (x i + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2 := by
  have h (i : Fin n) :
      (a + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2 +
        (a + b) * (x i - a) + 2 * ((x i - a) * ((n : ℝ) - 1 - 2 * (i.val : ℝ))) ≤
        (x i + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2 := by
    nlinarith only [gap_product hab (ha i) (hxi i)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (compact_pairing x hx a))) hs

end UnitaryWeight

end ClassicalFPP
