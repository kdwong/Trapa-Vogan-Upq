import ClassicalFPP.SectionFourOriginalContentPartition
import ClassicalFPP.SectionFourOriginalEigenCoordinates

noncomputable section
open Matrix ClassicalFPP.SectionSix
open scoped Classical

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (μ : Fin n → ℤ) (a : OriginalContentLevels μ)

def originalContentPositiveRank := Fintype.card (OriginalPositiveContentAxes μ a)
def originalContentNegativeRank := Fintype.card (OriginalNegativeContentAxes μ a)

local notation "p" => originalContentPositiveRank μ a
local notation "q" => originalContentNegativeRank μ a

/-- The canonical signature coordinates enumerate the actual original
positive and negative axes at this content level, in the prescribed rows. -/
def originalContentFactorEquiv : Fin (p + q) ≃ OriginalContentLevelAxes μ a :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fintype.equivFin (OriginalPositiveContentAxes μ a)).symm
      (Fintype.equivFin (OriginalNegativeContentAxes μ a)).symm).trans
        (originalContentRowEquiv μ a))

theorem originalContentFactorEquiv_content (i : Fin (p + q)) :
    signedContent μ (originalContentFactorEquiv μ a i).val =
      compactFactorSignedLevel p q a.val i := by
  have hsum (t : Fin p ⊕ Fin q) :
      signedContent μ ((originalContentRowEquiv μ a)
        ((Equiv.sumCongr (Fintype.equivFin (OriginalPositiveContentAxes μ a)).symm
          (Fintype.equivFin (OriginalNegativeContentAxes μ a)).symm) t)).val =
            Sum.elim (fun _ : Fin p ↦ a.val) (fun _ : Fin q ↦ -a.val) t := by
    cases t with
    | inl j => exact ((Fintype.equivFin (OriginalPositiveContentAxes μ a)).symm j).property
    | inr j => exact ((Fintype.equivFin (OriginalNegativeContentAxes μ a)).symm j).property
  exact hsum (finSumFinEquiv.symm i)

theorem originalContentFactorEquiv_sign (i : Fin (p + q)) :
    originalContentLevelSign μ a (originalContentFactorEquiv μ a i) =
      compactFactorSigns p q i := by
  unfold originalContentLevelSign
  rw [originalContentFactorEquiv_content]
  have hp := originalContentLevel_positive μ a
  cases h : finSumFinEquiv.symm i <;>
    simp [compactFactorSigns, compactFactorSignedLevel, h, hp, not_lt_of_ge (neg_nonpos.mpr hp.le)]

theorem originalContentFactorEquiv_signatureMatrix :
    Matrix.reindexAlgEquiv ℝ ℝ (originalContentFactorEquiv μ a).symm
      (Matrix.diagonal (originalContentLevelSign μ a)) =
        Matrix.diagonal (compactFactorSigns p q) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.reindex, Matrix.diagonal_apply,
    originalContentFactorEquiv_sign]

theorem originalContentFactorEquiv_rotation :
    Matrix.reindexAlgEquiv ℝ ℝ
      (Equiv.sumCongr (originalContentFactorEquiv μ a).symm (originalContentFactorEquiv μ a).symm)
      (weightedRotation (fun i : OriginalContentLevelAxes μ a ↦ signedContent μ i.val)) =
        weightedRotation (compactFactorSignedLevel p q a.val) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.reindex_apply, Matrix.reindex, weightedRotation,
      Matrix.fromBlocks, Matrix.diagonal_apply, originalContentFactorEquiv_content]

end ClassicalFPP.SectionFour
