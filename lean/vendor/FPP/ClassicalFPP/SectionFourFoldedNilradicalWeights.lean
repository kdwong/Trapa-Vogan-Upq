import ClassicalFPP.SectionFourFoldedWeight

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- The contribution of one real grading to a positive root sum. -/
def gradingSign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem gradingSign_of_pos {x : ℝ} (hx : 0 < x) : gradingSign x = 1 := by
  simp [gradingSign, hx]

theorem gradingSign_of_neg {x : ℝ} (hx : x < 0) : gradingSign x = -1 := by
  simp [gradingSign, hx, not_lt_of_ge hx.le]

variable {I : Type*} [Fintype I] [DecidableEq I]
  (r : I → Bool) (c : I → ℝ)

/-- The coefficient of a compact coordinate in the symplectic
noncompact radical determinant weight. The last term accounts for
the doubled diagonal root. -/
def symplecticRadicalWeightCoefficient (i : I) : ℤ :=
  (∑ j, gradingSign (c i + c j)) + gradingSign (c i)

/-- The unitary noncompact radical retains the pairs in opposite rows.
The coefficient here is expressed in the original signed coordinates. -/
def unitaryRadicalSignedCoefficient (i : I) : ℤ :=
  ∑ j, if r j = r i then 0 else gradingSign (c i + c j)

def oppositeRowCount (i : I) : ℤ :=
  ∑ j, if r j = r i then 0 else 1

private theorem grading_sum_partition (i : I) :
    (∑ j, gradingSign (c i + c j)) =
      (∑ j, if r j = r i then gradingSign (c i + c j) else 0) +
        unitaryRadicalSignedCoefficient r c i := by
  rw [unitaryRadicalSignedCoefficient, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r j = r i <;> simp [h]

private theorem row_count_partition (i : I) :
    (∑ j : I, if r j = r i then (1 : ℤ) else 0) + oppositeRowCount r i =
      (Fintype.card I : ℤ) := by
  rw [oppositeRowCount, ← Finset.sum_add_distrib]
  have h (j : I) :
      (if r j = r i then (1 : ℤ) else 0) + (if r j = r i then 0 else 1) = 1 := by
    by_cases h : r j = r i <;> simp [h]
  simp_rw [h]
  simp

variable (hpos : ∀ j, r j = true → 0 ≤ c j) (hneg : ∀ j, r j = false → c j ≤ 0)

include hpos hneg in
theorem symplectic_unitary_positive_shift (i : I) (hi : 0 < c i) :
    symplecticRadicalWeightCoefficient c i - unitaryRadicalSignedCoefficient r c i +
      oppositeRowCount r i = (Fintype.card I : ℤ) + 1 := by
  have hri : r i = true := by
    cases h : r i
    · have hn := hneg i h
      linarith
    · rfl
  have hsame :
      (∑ j, if r j = r i then gradingSign (c i + c j) else 0) =
        ∑ j, if r j = r i then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : r j = r i
    · have hj := hpos j (h.trans hri)
      simp [h, gradingSign_of_pos (add_pos_of_pos_of_nonneg hi hj)]
    · simp [h]
  rw [symplecticRadicalWeightCoefficient, grading_sum_partition r c i,
    gradingSign_of_pos hi, hsame]
  have hcard := row_count_partition r i
  omega

include hpos hneg in
theorem symplectic_unitary_negative_shift (i : I) (hi : c i < 0) :
    -symplecticRadicalWeightCoefficient c i + unitaryRadicalSignedCoefficient r c i +
      oppositeRowCount r i = (Fintype.card I : ℤ) + 1 := by
  have hri : r i = false := by
    cases h : r i
    · rfl
    · have hp := hpos i h
      linarith
  have hsame :
      (∑ j, if r j = r i then gradingSign (c i + c j) else 0) =
        -(∑ j, if r j = r i then (1 : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : r j = r i
    · have hj := hneg j (h.trans hri)
      simp [h, gradingSign_of_neg (add_neg_of_neg_of_nonpos hi hj)]
    · simp [h]
  rw [symplecticRadicalWeightCoefficient, grading_sum_partition r c i,
    gradingSign_of_neg hi, hsame]
  have hcard := row_count_partition r i
  omega

def nativeLeviWeightCoordinate (μ : I → ℤ) (i : I) : ℤ :=
  if r i then μ i - symplecticRadicalWeightCoefficient c i
  else -(μ i - symplecticRadicalWeightCoefficient c i)

def foldedUnitaryLeviWeightCoordinate (μ : I → ℤ) (i : I) : ℤ :=
  if r i then μ i + oppositeRowCount r i - unitaryRadicalSignedCoefficient r c i
  else -μ i + oppositeRowCount r i + unitaryRadicalSignedCoefficient r c i

include hpos hneg in
/-- The independently computed inducing weights have the common
determinant translation on every positive absolute-content factor. -/
theorem folded_unitary_levi_weight_translation (μ : I → ℤ) (i : I) (hi : c i ≠ 0) :
    foldedUnitaryLeviWeightCoordinate r c μ i =
      nativeLeviWeightCoordinate r c μ i + ((Fintype.card I : ℤ) + 1) := by
  by_cases hri : r i = true
  · have hci : 0 < c i := lt_of_le_of_ne (hpos i hri) (Ne.symm hi)
    have hs := symplectic_unitary_positive_shift r c hpos hneg i hci
    simp only [foldedUnitaryLeviWeightCoordinate, nativeLeviWeightCoordinate, hri,
      Bool.true_eq, ↓reduceIte]
    omega
  · have hrf : r i = false := Bool.eq_false_iff.mpr hri
    have hci : c i < 0 := lt_of_le_of_ne (hneg i hrf) hi
    have hs := symplectic_unitary_negative_shift r c hpos hneg i hci
    simp only [foldedUnitaryLeviWeightCoordinate, nativeLeviWeightCoordinate, hrf,
      Bool.false_eq_true, ↓reduceIte]
    omega

def originalFoldedRow {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) : Bool :=
  decide (0 < site μ i)

theorem signedContent_originalFoldedRow_nonneg {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : originalFoldedRow μ i = true) : 0 ≤ signedContent μ i := by
  have hs : 0 < site μ i := by simpa [originalFoldedRow] using hi
  rw [signedContent_of_nonneg μ i hs.le]
  exact le_max_left _ _

theorem signedContent_originalFoldedRow_nonpos {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : originalFoldedRow μ i = false) : signedContent μ i ≤ 0 := by
  have hs : ¬ 0 < site μ i := by simpa [originalFoldedRow] using hi
  rw [signedContent_of_nonpos μ i (le_of_not_gt hs)]
  exact neg_nonpos.mpr (le_max_left _ _)

/-- The inducing-weight computation specialized to the original signed
contents. No nonvanishing condition is imposed on other contents. -/
theorem original_folded_levi_weight_translation {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : signedContent μ i ≠ 0) :
    foldedUnitaryLeviWeightCoordinate (originalFoldedRow μ) (signedContent μ) μ i =
      nativeLeviWeightCoordinate (originalFoldedRow μ) (signedContent μ) μ i + (n + 1 : ℕ) := by
  simpa using folded_unitary_levi_weight_translation (originalFoldedRow μ) (signedContent μ)
    (signedContent_originalFoldedRow_nonneg μ) (signedContent_originalFoldedRow_nonpos μ) μ i hi

end ClassicalFPP.SectionFour
