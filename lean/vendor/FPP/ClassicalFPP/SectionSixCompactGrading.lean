import ClassicalFPP.SectionSixOrthogonalBasis
import Mathlib.Analysis.Complex.Basic

/-! Compact real rotations and their paired diagonal grading coordinates. -/

noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable (E I : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

def compactPairRotation (a : I → ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks 0 (-Matrix.diagonal a) (Matrix.diagonal a) 0

def compactPairGrading (a : I → ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 0 (-Complex.I • Matrix.diagonal (fun i ↦ (a i : ℂ)))
    (Complex.I • Matrix.diagonal (fun i ↦ (a i : ℂ))) 0

def compactPairWeightDiagonal (a : I → ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (a i : ℂ))) 0 0
    (-Matrix.diagonal (fun i ↦ (a i : ℂ)))

theorem compactPairRotation_transpose (a : I → ℝ) :
    (compactPairRotation I a).transpose = -compactPairRotation I a := by
  simp [compactPairRotation, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

theorem compactPairGrading_eq_imaginary_rotation (a : I → ℝ) :
    compactPairGrading I a = Complex.I • (compactPairRotation I a).map (algebraMap ℝ ℂ) := by
  ext (i | i) (j | j) <;>
    simp [compactPairGrading, compactPairRotation, Matrix.fromBlocks, Matrix.smul_apply,
      Matrix.map_apply, Matrix.diagonal_apply, smul_eq_mul] <;> split_ifs <;> simp

theorem compactPairGrading_basis (a : I → ℝ) :
    compactPairGrading I a * compactPairBasis I = compactPairBasis I * compactPairWeightDiagonal I a := by
  simp only [compactPairGrading, compactPairBasis, compactPairWeightDiagonal, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, smul_mul_assoc, mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  ext (i | i) (j | j) <;>
    simp [Matrix.fromBlocks, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul] <;>
    split_ifs <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

def compactRowRotation (a : I → ℝ) : Matrix (CompactRowIndex E I) (CompactRowIndex E I) ℝ :=
  Matrix.fromBlocks 0 0 0 (compactPairRotation I a)

def compactRowGrading (a : I → ℝ) : Matrix (CompactRowIndex E I) (CompactRowIndex E I) ℂ :=
  Matrix.fromBlocks 0 0 0 (compactPairGrading I a)

def compactRowWeightDiagonal (a : I → ℝ) : Matrix (CompactRowIndex E I) (CompactRowIndex E I) ℂ :=
  Matrix.fromBlocks 0 0 0 (compactPairWeightDiagonal I a)

def compactRowWeight (a : I → ℝ) : CompactRowIndex E I → ℝ
  | .inl _ => 0
  | .inr (.inl i) => a i
  | .inr (.inr i) => -a i

theorem compactRowWeight_opposite (a : I → ℝ) (i : CompactRowIndex E I) :
    compactRowWeight E I a (compactRowOpposite E I i) = -compactRowWeight E I a i := by
  rcases i with i | i | i <;> simp [compactRowWeight, compactRowOpposite]

theorem compactRowWeightDiagonal_eq (a : I → ℝ) :
    compactRowWeightDiagonal E I a = Matrix.diagonal (fun i ↦ (compactRowWeight E I a i : ℂ)) := by
  ext (i | i | i) (j | j | j) <;>
    simp [compactRowWeightDiagonal, compactPairWeightDiagonal, compactRowWeight,
      Matrix.fromBlocks, Matrix.diagonal_apply] <;> split_ifs <;> simp

theorem compactRowRotation_transpose (a : I → ℝ) :
    (compactRowRotation E I a).transpose = -compactRowRotation E I a := by
  simp [compactRowRotation, compactPairRotation_transpose, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

theorem compactRowGrading_eq_imaginary_rotation (a : I → ℝ) :
    compactRowGrading E I a = Complex.I • (compactRowRotation E I a).map (algebraMap ℝ ℂ) := by
  ext (i | i) (j | j)
  · simp [compactRowGrading, compactRowRotation, Matrix.fromBlocks, Matrix.smul_apply]
  · simp [compactRowGrading, compactRowRotation, Matrix.fromBlocks, Matrix.smul_apply]
  · simp [compactRowGrading, compactRowRotation, Matrix.fromBlocks, Matrix.smul_apply]
  · exact congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ ↦ M i j)
      (compactPairGrading_eq_imaginary_rotation I a)

theorem compactRowGrading_basis (a : I → ℝ) :
    compactRowGrading E I a * compactRowBasis E I = compactRowBasis E I * compactRowWeightDiagonal E I a := by
  simp [compactRowGrading, compactRowBasis, compactRowWeightDiagonal,
    Matrix.fromBlocks_multiply, compactPairGrading_basis]

variable (F K : Type*) [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

def realOrthogonalSignatureMatrix : Matrix (OrthogonalCompactIndex E I F K)
    (OrthogonalCompactIndex E I F K) ℝ := Matrix.fromBlocks 1 0 0 (-1)

def signatureRotationMatrix (a : I → ℝ) (b : K → ℝ) : Matrix (OrthogonalCompactIndex E I F K)
    (OrthogonalCompactIndex E I F K) ℝ :=
  Matrix.fromBlocks (compactRowRotation E I a) 0 0 (compactRowRotation F K b)

def signatureGradingMatrix (a : I → ℝ) (b : K → ℝ) : Matrix (OrthogonalCompactIndex E I F K)
    (OrthogonalCompactIndex E I F K) ℂ :=
  Matrix.fromBlocks (compactRowGrading E I a) 0 0 (compactRowGrading F K b)

def signatureCompactWeight (a : I → ℝ) (b : K → ℝ) : OrthogonalCompactIndex E I F K → ℝ :=
  Sum.elim (compactRowWeight E I a) (compactRowWeight F K b)

theorem realOrthogonalSignatureMatrix_map :
    (realOrthogonalSignatureMatrix E I F K).map (algebraMap ℝ ℂ) = orthogonalSignatureMatrix E I F K := by
  ext (i | i) (j | j) <;>
    simp [realOrthogonalSignatureMatrix, orthogonalSignatureMatrix, Matrix.fromBlocks,
      Matrix.map_apply, Matrix.one_apply] <;> split_ifs <;> simp

theorem signatureCompactWeight_opposite (a : I → ℝ) (b : K → ℝ)
    (i : OrthogonalCompactIndex E I F K) :
    signatureCompactWeight E I F K a b (orthogonalCompactOpposite E I F K i) =
      -signatureCompactWeight E I F K a b i := by
  cases i <;> simp [signatureCompactWeight, orthogonalCompactOpposite, compactRowWeight_opposite]

theorem signatureRotationMatrix_mem (a : I → ℝ) (b : K → ℝ) :
    signatureRotationMatrix E I F K a b ∈
      skewAdjointMatricesLieSubalgebra (realOrthogonalSignatureMatrix E I F K) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (signatureRotationMatrix E I F K a b).transpose * realOrthogonalSignatureMatrix E I F K =
    realOrthogonalSignatureMatrix E I F K * -signatureRotationMatrix E I F K a b
  simp [signatureRotationMatrix, realOrthogonalSignatureMatrix, Matrix.fromBlocks_transpose,
    compactRowRotation_transpose, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]

def signatureRotation (a : I → ℝ) (b : K → ℝ) :
    skewAdjointMatricesLieSubalgebra (realOrthogonalSignatureMatrix E I F K) :=
  ⟨signatureRotationMatrix E I F K a b, signatureRotationMatrix_mem E I F K a b⟩

theorem signatureGradingMatrix_eq_imaginary_rotation (a : I → ℝ) (b : K → ℝ) :
    signatureGradingMatrix E I F K a b =
      Complex.I • (signatureRotationMatrix E I F K a b).map (algebraMap ℝ ℂ) := by
  ext (i | i) (j | j)
  · exact congrArg (fun M : Matrix (CompactRowIndex E I) (CompactRowIndex E I) ℂ ↦ M i j)
      (compactRowGrading_eq_imaginary_rotation E I a)
  · simp [signatureGradingMatrix, signatureRotationMatrix, Matrix.fromBlocks, Matrix.smul_apply]
  · simp [signatureGradingMatrix, signatureRotationMatrix, Matrix.fromBlocks, Matrix.smul_apply]
  · exact congrArg (fun M : Matrix (CompactRowIndex F K) (CompactRowIndex F K) ℂ ↦ M i j)
      (compactRowGrading_eq_imaginary_rotation F K b)

theorem signatureGradingMatrix_basis (a : I → ℝ) (b : K → ℝ) :
    signatureGradingMatrix E I F K a b * orthogonalCompactBasis E I F K =
      orthogonalCompactBasis E I F K *
        Matrix.diagonal (fun i ↦ (signatureCompactWeight E I F K a b i : ℂ)) := by
  have hd : Matrix.diagonal (fun i ↦ (signatureCompactWeight E I F K a b i : ℂ)) =
      Matrix.fromBlocks (compactRowWeightDiagonal E I a) 0 0 (compactRowWeightDiagonal F K b) := by
    rw [compactRowWeightDiagonal_eq, compactRowWeightDiagonal_eq]
    ext (i | i) (j | j) <;> simp [signatureCompactWeight, Matrix.diagonal_apply, Matrix.fromBlocks]
  rw [hd]
  simp [signatureGradingMatrix, orthogonalCompactBasis, Matrix.fromBlocks_multiply,
    mul_smul_comm, smul_mul_assoc, compactRowGrading_basis]

theorem signatureGradingMatrix_diagonalization (a : I → ℝ) (b : K → ℝ) :
    orthogonalCompactBasisInverse E I F K * signatureGradingMatrix E I F K a b *
      orthogonalCompactBasis E I F K =
        Matrix.diagonal (fun i ↦ (signatureCompactWeight E I F K a b i : ℂ)) := by
  rw [Matrix.mul_assoc, signatureGradingMatrix_basis, ← Matrix.mul_assoc,
    orthogonalCompactBasis_inverse_mul, Matrix.one_mul]

end ClassicalFPP.SectionSix
