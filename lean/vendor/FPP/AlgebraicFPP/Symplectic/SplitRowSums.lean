import ClassicalFPP.SectionFourFoldedNilradicalWeights
import ClassicalFPP.UnitaryBlockData

/-! The two row contributions to the noncompact shift and their
relation with the half-sum of the full radical. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFour.LevelRefinement

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

private theorem block_sum {r k : ℕ} (f : Fin r → Fin k) (w : Fin k → ℕ)
    (hw : ∀ j, (Finset.univ.filter fun i ↦ f i = j).card = w j) (l : Fin k)
    (x : ℝ) (y : Fin r → ℝ)
    (h₁ : ∀ j, y j < x ↔ f j < l) (h₂ : ∀ j, x < y j ↔ l < f j) :
    (∑ j, (gradingSign (x - y j) : ℝ)) =
      (∑ j, if j < l then (w j : ℝ) else 0) -
        ∑ j, if l < j then (w j : ℝ) else 0 := by
  let g (j : Fin k) : ℝ := (if j < l then 1 else 0) - if l < j then 1 else 0
  have hg (j : Fin r) : (gradingSign (x - y j) : ℝ) = g (f j) := by
    unfold g
    simp only [← h₁ j,← h₂ j]
    rcases lt_trichotomy (y j) x with h|h|h
    · rw [gradingSign_of_pos (sub_pos.mpr h),if_pos h,if_neg h.not_gt]
      norm_num
    · rw [h,sub_self]
      simp [gradingSign]
    rw [gradingSign_of_neg (sub_neg.mpr h),if_pos h,if_neg h.not_gt]
    norm_num
  simp_rw [hg]
  rw [← Finset.sum_fiberwise' Finset.univ f g,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const,hw,nsmul_eq_mul]
  simp only [g,mul_sub,mul_ite,mul_one,mul_zero]

theorem sum_top_blocks (hd : d.IsValid) (k : Fin d.length) (x : ℝ) (y : Fin p → ℝ)
    (h₁ : ∀ i, y i < x ↔ d.topBlock i < k) (h₂ : ∀ i, x < y i ↔ k < d.topBlock i) :
    (∑ i, (gradingSign (x - y i) : ℝ)) = d.noncompactShift false k :=
  block_sum d.topBlock (fun j ↦ (d.block j).topSize) hd.2.2.1 k x y h₁ h₂

theorem sum_bottom_blocks (hd : d.IsValid) (k : Fin d.length) (x : ℝ) (y : Fin q → ℝ)
    (h₁ : ∀ i, y i < x ↔ d.bottomBlock i < k) (h₂ : ∀ i, x < y i ↔ k < d.bottomBlock i) :
    (∑ i, (gradingSign (x - y i) : ℝ)) = d.noncompactShift true k :=
  block_sum d.bottomBlock (fun j ↦ (d.block j).bottomSize) hd.2.2.2.1 k x y h₁ h₂

theorem half_sum_blocks (k : Fin d.length) :
    d.noncompactShift false k + d.noncompactShift true k = 2 * d.rhoRadical k := by
  simp only [UnitaryBlockDatum.noncompactShift,UnitaryBlockDatum.rhoRadical,
    Bool.false_eq_true,if_false,if_true]
  have h (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  simp only [h,Finset.sum_add_distrib]
  ring

theorem reverse_sign (x : ℝ) : gradingSign (-x) = -gradingSign x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [gradingSign_of_neg h,gradingSign_of_pos (neg_pos.mpr h)]
    norm_num
  · simp [h,gradingSign]
  rw [gradingSign_of_pos h,gradingSign_of_neg (neg_neg_of_pos h)]

end ClassicalFPP.SectionFour.LevelRefinement
