import ClassicalFPP.SectionSixRotationLevels
import ClassicalFPP.SectionSixCompactGrading

/-! Positive rotation levels in the original two signature rows. -/

noncomputable section
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

def signaturePlaneReorder : (E ⊕ F) ⊕ ((I ⊕ K) ⊕ (I ⊕ K)) ≃ OrthogonalCompactIndex E I F K where
  toFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr f) => .inr (.inl f)
    | .inr (.inl (.inl i)) => .inl (.inr (.inl i))
    | .inr (.inl (.inr k)) => .inr (.inr (.inl k))
    | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
    | .inr (.inr (.inr k)) => .inr (.inr (.inr k))
  invFun
    | .inl (.inl e) => .inl (.inl e)
    | .inr (.inl f) => .inl (.inr f)
    | .inl (.inr (.inl i)) => .inr (.inl (.inl i))
    | .inr (.inr (.inl k)) => .inr (.inl (.inr k))
    | .inl (.inr (.inr i)) => .inr (.inr (.inl i))
    | .inr (.inr (.inr k)) => .inr (.inr (.inr k))
  left_inv := by rintro ((e | f) | ((i | k) | (i | k))) <;> rfl
  right_inv := by rintro ((e | (i | i)) | (f | (k | k))) <;> rfl

def signatureZeroAxisForm : Matrix (E ⊕ F) (E ⊕ F) ℝ := Matrix.fromBlocks 1 0 0 (-1)

def signaturePlaneSign : I ⊕ K → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

theorem signatureRotationMatrix_merged_planes (a : I → ℝ) (b : K → ℝ) :
    (signatureRotationMatrix E I F K a b).submatrix
      (signaturePlaneReorder E I F K) (signaturePlaneReorder E I F K) =
      zeroRotationExtension (Z := E ⊕ F) (weightedRotation (Sum.elim a b)) := by
  ext ((e | f) | ((i | k) | (i | k))) ((e' | f') | ((i' | k') | (i' | k')))
  all_goals simp [Matrix.submatrix_apply, signaturePlaneReorder, signatureRotationMatrix,
    compactRowRotation, compactPairRotation, zeroRotationExtension, weightedRotation,
    Matrix.diagonal_apply]

theorem realSignatureForm_merged_planes :
    (realOrthogonalSignatureMatrix E I F K).submatrix
      (signaturePlaneReorder E I F K) (signaturePlaneReorder E I F K) =
      Matrix.fromBlocks (signatureZeroAxisForm E F) 0 0
        (doubledRealForm (Matrix.diagonal (signaturePlaneSign I K))) := by
  ext ((e | f) | ((i | k) | (i | k))) ((e' | f') | ((i' | k') | (i' | k')))
  all_goals simp [Matrix.submatrix_apply, signaturePlaneReorder, realOrthogonalSignatureMatrix,
    signatureZeroAxisForm, doubledRealForm, signaturePlaneSign, Matrix.diagonal_apply,
    Matrix.one_apply]
  all_goals split_ifs <;> norm_num

def signatureLevelIndexEquiv (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) :
    RotationNormalIndex (E ⊕ F) (Sum.elim a b) ≃ OrthogonalCompactIndex E I F K :=
  (rotationNormalIndexEquiv (A := E ⊕ F) (Sum.elim a b)
    (by rintro (i | k); exact ha i; exact hb k)).trans (signaturePlaneReorder E I F K)

theorem signature_rotation_level_coordinates (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) :
    (signatureRotationMatrix E I F K a b).submatrix
      (signatureLevelIndexEquiv E I F K a b ha hb) (signatureLevelIndexEquiv E I F K a b ha hb) =
      fullRotationOperator (Z := RotationZeroSpaceIndex (E ⊕ F) (Sum.elim a b))
        (I := RotationLevelIndex (Sum.elim a b)) (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val) := by
  calc
    _ = ((signatureRotationMatrix E I F K a b).submatrix
          (signaturePlaneReorder E I F K) (signaturePlaneReorder E I F K)).submatrix
          (rotationNormalIndexMap (Sum.elim a b)) (rotationNormalIndexMap (Sum.elim a b)) := rfl
    _ = _ := by
      rw [signatureRotationMatrix_merged_planes]
      exact rotation_operator_normal_coordinates (Sum.elim a b)

theorem signature_form_level_coordinates (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k) :
    (realOrthogonalSignatureMatrix E I F K).submatrix
      (signatureLevelIndexEquiv E I F K a b ha hb) (signatureLevelIndexEquiv E I F K a b ha hb) =
      fullRotationForm
        (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K))
        (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K)) := by
  calc
    _ = ((realOrthogonalSignatureMatrix E I F K).submatrix
          (signaturePlaneReorder E I F K) (signaturePlaneReorder E I F K)).submatrix
          (rotationNormalIndexMap (Sum.elim a b)) (rotationNormalIndexMap (Sum.elim a b)) := rfl
    _ = _ := by
      rw [realSignatureForm_merged_planes]
      exact rotation_form_normal_coordinates (Sum.elim a b) _ _

end ClassicalFPP.SectionSix
