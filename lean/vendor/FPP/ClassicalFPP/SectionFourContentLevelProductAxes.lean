import ClassicalFPP.SectionFourLocalShiftedSites
import ClassicalFPP.SectionFourCompactFactorBlocks

noncomputable section
open scoped Classical

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)

abbrev ContentLocalComplement := {i : Fin n // |c i| ≠ a}

def contentLocalComplementSet : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ |c i| ≠ a)

local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => (contentLocalComplementSet c a).card

private def complementAxis : Fin m ≃ ContentLocalComplement c a :=
  ((contentLocalComplementSet c a).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i ↦ by simp [contentLocalComplementSet])

private def levelAxis (b : ℝ) :
    Fin (contentLevelIndexSet c b).card ≃ {i : Fin n // c i = b} :=
  ((contentLevelIndexSet c b).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i ↦ by simp [contentLevelIndexSet])

private def positiveLevelAxis :=
  levelAxis c a

private def negativeLevelAxis :=
  Fin.revPerm.trans (levelAxis c (-a))

private def rowEquiv : ({i : Fin n // c i = a} ⊕ {i : Fin n // c i = -a}) ≃
    {i : Fin n // |c i| = a} :=
  Equiv.ofBijective
    (Sum.elim (fun i ↦ ⟨i.val, by rw [i.property, abs_of_pos ha]⟩)
      (fun i ↦ ⟨i.val, by rw [i.property, abs_neg, abs_of_pos ha]⟩))
    (by
      constructor
      · intro i j h
        cases i with
        | inl i =>
          cases j with
          | inl j =>
            have he : i.val = j.val := congrArg (fun k : {i : Fin n // |c i| = a} ↦ k.val) h
            exact congrArg Sum.inl (Subtype.ext he)
          | inr j =>
            have he : c i.val = c j.val := congrArg c (congrArg Subtype.val h)
            rw [i.property, j.property] at he
            linarith
        | inr i =>
          cases j with
          | inl j =>
            have he : c i.val = c j.val := congrArg c (congrArg Subtype.val h)
            rw [i.property, j.property] at he
            linarith
          | inr j =>
            have he : i.val = j.val := congrArg (fun k : {i : Fin n // |c i| = a} ↦ k.val) h
            exact congrArg Sum.inr (Subtype.ext he)
      · rintro ⟨i, hi⟩
        rcases (abs_eq (le_of_lt ha)).mp hi with h | h
        · exact ⟨.inl ⟨i, h⟩, rfl⟩
        · exact ⟨.inr ⟨i, h⟩, rfl⟩)

/-- The ordered original axes of the chosen positive factor. The upper
row has increasing original indices and the lower row has decreasing ones. -/
def contentLocalFactorAxes : Fin (p + q) ≃ {i : Fin n // |c i| = a} :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (positiveLevelAxis c a) (negativeLevelAxis c a)).trans (rowEquiv c a ha))

/-- The original axes split into the chosen positive factor in its
unitary row order and its entire complement. -/
def contentLocalProductAxes : Fin n ≃ Fin (p + q) ⊕ Fin m :=
  (Equiv.sumCompl (fun i : Fin n ↦ |c i| = a)).symm.trans
    (Equiv.sumCongr (contentLocalFactorAxes c a ha).symm (complementAxis c a).symm)

theorem contentLocalProductAxes_inl (i : Fin (p + q)) :
    (contentLocalProductAxes c a ha).symm (.inl i) = (contentLocalFactorAxes c a ha i).val := by
  simp [contentLocalProductAxes, Equiv.sumCompl_apply_inl]

theorem contentLocalProductAxes_top (i : Fin p) :
    (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inl i))) =
      contentLevelIndex c a i := by
  rw [contentLocalProductAxes_inl]
  change (contentLocalFactorAxes c a ha (finSumFinEquiv (.inl i))).val = _
  unfold contentLocalFactorAxes
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem contentLocalProductAxes_bottom (i : Fin q) :
    (contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inr i))) =
      contentNegativeLevelIndex c a i := by
  rw [contentLocalProductAxes_inl]
  change (contentLocalFactorAxes c a ha (finSumFinEquiv (.inr i))).val = _
  unfold contentLocalFactorAxes
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

theorem contentLocalProductAxes_complement (j : Fin m) :
    |c ((contentLocalProductAxes c a ha).symm (.inr j))| ≠ a :=
  (complementAxis c a j).property

theorem contentLocalProductAxes_complement_mono :
    StrictMono (fun j : Fin m ↦ (contentLocalProductAxes c a ha).symm (.inr j)) :=
  ((contentLocalComplementSet c a).orderEmbOfFin rfl).strictMono

theorem contentLocalProductAxes_abs_disjoint (i : Fin (p + q)) (j : Fin m) :
    |c ((contentLocalProductAxes c a ha).symm (.inl i))| ≠
      |c ((contentLocalProductAxes c a ha).symm (.inr j))| := by
  rw [contentLocalProductAxes_inl, (contentLocalFactorAxes c a ha i).property]
  exact Ne.symm (contentLocalProductAxes_complement c a ha j)

/-- The restricted grading on the chosen factor is precisely the
standard ordered positive and negative content parameter. -/
theorem contentLocalProductAxes_factor_grading :
    c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl = compactFactorSignedLevel p q a := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    change c ((contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inl j)))) =
      Sum.elim (fun _ : Fin p ↦ a) (fun _ : Fin q ↦ -a) (finSumFinEquiv.symm (finSumFinEquiv (.inl j)))
    rw [Equiv.symm_apply_apply, contentLocalProductAxes_top]
    exact contentLevelIndex_level c a j
  | inr j =>
    change c ((contentLocalProductAxes c a ha).symm (.inl (finSumFinEquiv (.inr j)))) =
      Sum.elim (fun _ : Fin p ↦ a) (fun _ : Fin q ↦ -a) (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))
    rw [Equiv.symm_apply_apply, contentLocalProductAxes_bottom]
    exact contentNegativeLevelIndex_level c a j

end ClassicalFPP.SectionFour
