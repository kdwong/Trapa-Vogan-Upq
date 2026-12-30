import ClassicalFPP.SectionSixPairedBasis
import ClassicalFPP.SectionSixMatrixCongruence

/-! The signature orthogonal Lie algebra in explicit compact paired coordinates. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

abbrev OrthogonalCompactIndex := CompactRowIndex E I ⊕ CompactRowIndex F K

def orthogonalCompactOpposite : OrthogonalCompactIndex E I F K → OrthogonalCompactIndex E I F K :=
  Sum.map (compactRowOpposite E I) (compactRowOpposite F K)

theorem orthogonalCompactOpposite_involutive :
    Function.Involutive (orthogonalCompactOpposite E I F K) := by
  rintro (i | i)
  · exact congrArg Sum.inl (compactRowOpposite_involutive E I i)
  · exact congrArg Sum.inr (compactRowOpposite_involutive F K i)

def orthogonalRowColor : OrthogonalCompactIndex E I F K → Bool
  | .inl _ => true
  | .inr _ => false

theorem orthogonalRowColor_opposite (i : OrthogonalCompactIndex E I F K) :
    orthogonalRowColor E I F K (orthogonalCompactOpposite E I F K i) =
      orthogonalRowColor E I F K i := by cases i <;> rfl

def orthogonalSignatureMatrix : Matrix (OrthogonalCompactIndex E I F K)
    (OrthogonalCompactIndex E I F K) ℂ := Matrix.fromBlocks 1 0 0 (-1)

def orthogonalCompactBasis : Matrix (OrthogonalCompactIndex E I F K)
    (OrthogonalCompactIndex E I F K) ℂ :=
  Matrix.fromBlocks (compactRowBasis E I) 0 0 (Complex.I • compactRowBasis F K)

def orthogonalCompactBasisInverse : Matrix (OrthogonalCompactIndex E I F K)
    (OrthogonalCompactIndex E I F K) ℂ :=
  Matrix.fromBlocks (compactRowBasisInverse E I) 0 0 (-Complex.I • compactRowBasisInverse F K)

theorem orthogonalCompactBasis_inverse_mul :
    orthogonalCompactBasisInverse E I F K * orthogonalCompactBasis E I F K = 1 := by
  simp [orthogonalCompactBasisInverse, orthogonalCompactBasis, Matrix.fromBlocks_multiply,
    smul_mul_assoc, mul_smul_comm, smul_smul, compactRowBasis_inverse_mul,
    Complex.I_mul_I, Matrix.fromBlocks_one]

theorem orthogonalCompactBasis_mul_inverse :
    orthogonalCompactBasis E I F K * orthogonalCompactBasisInverse E I F K = 1 := by
  simp [orthogonalCompactBasisInverse, orthogonalCompactBasis, Matrix.fromBlocks_multiply,
    smul_mul_assoc, mul_smul_comm, smul_smul, compactRowBasis_mul_inverse,
    Complex.I_mul_I, Matrix.fromBlocks_one]

theorem orthogonalCompactPairingMatrix :
    orthogonalPairingMatrix (orthogonalCompactOpposite E I F K) =
      Matrix.fromBlocks (orthogonalPairingMatrix (compactRowOpposite E I)) 0 0
        (orthogonalPairingMatrix (compactRowOpposite F K)) := by
  ext (i | i) (j | j) <;>
    simp [orthogonalPairingMatrix, orthogonalCompactOpposite, Matrix.fromBlocks]

theorem orthogonalCompactBasis_congruence :
    (orthogonalCompactBasis E I F K).transpose * orthogonalSignatureMatrix E I F K *
      orthogonalCompactBasis E I F K =
        orthogonalPairingMatrix (orthogonalCompactOpposite E I F K) := by
  rw [orthogonalCompactPairingMatrix]
  simp [orthogonalCompactBasis, orthogonalSignatureMatrix, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, smul_mul_assoc, mul_smul_comm, smul_smul,
    compactRowBasis_congruence, Complex.I_mul_I]

theorem orthogonalSignatureMatrix_transpose :
    (orthogonalSignatureMatrix E I F K).transpose = orthogonalSignatureMatrix E I F K := by
  simp [orthogonalSignatureMatrix, Matrix.fromBlocks_transpose]

theorem orthogonalSignatureMatrix_square :
    orthogonalSignatureMatrix E I F K * orthogonalSignatureMatrix E I F K = 1 := by
  simp [orthogonalSignatureMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem orthogonalSignatureMatrix_diagonal :
    orthogonalSignatureMatrix E I F K = Matrix.diagonal
      (fun i ↦ rowSign (orthogonalRowColor E I F K i)) := by
  ext (i | i) (j | j) <;>
    simp [orthogonalSignatureMatrix, orthogonalRowColor, rowSign,
      Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.one_apply] <;> split_ifs <;> simp

theorem orthogonalSignatureMatrix_conjugation
    (M : Matrix (OrthogonalCompactIndex E I F K) (OrthogonalCompactIndex E I F K) ℂ) :
    orthogonalSignatureMatrix E I F K * M * orthogonalSignatureMatrix E I F K =
      matrixTheta (orthogonalRowColor E I F K) M := by
  rw [orthogonalSignatureMatrix_diagonal]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, matrixTheta]
  ring

theorem orthogonalCompactBasis_commutes_signature :
    orthogonalSignatureMatrix E I F K * orthogonalCompactBasis E I F K =
      orthogonalCompactBasis E I F K * orthogonalSignatureMatrix E I F K := by
  simp [orthogonalSignatureMatrix, orthogonalCompactBasis, Matrix.fromBlocks_multiply]

theorem orthogonalCompactBasisInverse_commutes_signature :
    orthogonalCompactBasisInverse E I F K * orthogonalSignatureMatrix E I F K =
      orthogonalSignatureMatrix E I F K * orthogonalCompactBasisInverse E I F K := by
  simp [orthogonalSignatureMatrix, orthogonalCompactBasisInverse, Matrix.fromBlocks_multiply]

theorem orthogonalCompactBasis_theta
    (M : Matrix (OrthogonalCompactIndex E I F K) (OrthogonalCompactIndex E I F K) ℂ) :
    orthogonalCompactBasisInverse E I F K *
        (orthogonalSignatureMatrix E I F K * M * orthogonalSignatureMatrix E I F K) *
      orthogonalCompactBasis E I F K =
        matrixTheta (orthogonalRowColor E I F K)
          (orthogonalCompactBasisInverse E I F K * M * orthogonalCompactBasis E I F K) := by
  calc
    _ = (orthogonalCompactBasisInverse E I F K * orthogonalSignatureMatrix E I F K) * M *
        (orthogonalSignatureMatrix E I F K * orthogonalCompactBasis E I F K) := by
      simp only [Matrix.mul_assoc]
    _ = (orthogonalSignatureMatrix E I F K * orthogonalCompactBasisInverse E I F K) * M *
        (orthogonalCompactBasis E I F K * orthogonalSignatureMatrix E I F K) := by
      rw [orthogonalCompactBasisInverse_commutes_signature, orthogonalCompactBasis_commutes_signature]
    _ = orthogonalSignatureMatrix E I F K *
        (orthogonalCompactBasisInverse E I F K * M * orthogonalCompactBasis E I F K) *
          orthogonalSignatureMatrix E I F K := by simp only [Matrix.mul_assoc]
    _ = _ := orthogonalSignatureMatrix_conjugation E I F K _

def orthogonalCompactBasisInvertible : Invertible (orthogonalCompactBasis E I F K) :=
  invertibleOfRightInverse _ _ (orthogonalCompactBasis_mul_inverse E I F K)

def orthogonalSignatureInvertible : Invertible (orthogonalSignatureMatrix E I F K) :=
  invertibleOfRightInverse _ _ (orthogonalSignatureMatrix_square E I F K)

def orthogonalCompactLieEquiv :
    skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)) :=
  orthogonalFormCongruence (orthogonalSignatureMatrix E I F K)
    (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K))
    (orthogonalCompactBasis E I F K) (orthogonalCompactBasisInvertible E I F K)
    (orthogonalCompactBasis_congruence E I F K)

theorem orthogonalCompactLieEquiv_val
    (X : skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K)) :
    (orthogonalCompactLieEquiv E I F K X).val =
      orthogonalCompactBasisInverse E I F K * X.val * orthogonalCompactBasis E I F K := by
  exact orthogonalFormCongruence_val_of_inverse
    (orthogonalSignatureMatrix E I F K)
    (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K))
    (orthogonalCompactBasis E I F K) (orthogonalCompactBasisInvertible E I F K)
    (orthogonalCompactBasis_congruence E I F K)
    (orthogonalCompactBasisInverse E I F K) (orthogonalCompactBasis_inverse_mul E I F K) X

def orthogonalSignatureCartan :
    skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K) :=
  orthogonalFormCongruence (orthogonalSignatureMatrix E I F K)
    (orthogonalSignatureMatrix E I F K) (orthogonalSignatureMatrix E I F K)
    (orthogonalSignatureInvertible E I F K) (by rw [orthogonalSignatureMatrix_transpose,
      orthogonalSignatureMatrix_square, Matrix.one_mul])

theorem orthogonalSignatureCartan_val
    (X : skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K)) :
    (orthogonalSignatureCartan E I F K X).val =
      orthogonalSignatureMatrix E I F K * X.val * orthogonalSignatureMatrix E I F K := by
  exact orthogonalFormCongruence_val_of_inverse
    (orthogonalSignatureMatrix E I F K) (orthogonalSignatureMatrix E I F K)
    (orthogonalSignatureMatrix E I F K) (orthogonalSignatureInvertible E I F K)
    (by rw [orthogonalSignatureMatrix_transpose, orthogonalSignatureMatrix_square, Matrix.one_mul])
    (orthogonalSignatureMatrix E I F K) (orthogonalSignatureMatrix_square E I F K) X

theorem orthogonalCompactLieEquiv_theta
    (X : skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K)) :
    (orthogonalCompactLieEquiv E I F K (orthogonalSignatureCartan E I F K X)).val =
      matrixTheta (orthogonalRowColor E I F K) (orthogonalCompactLieEquiv E I F K X).val := by
  rw [orthogonalCompactLieEquiv_val, orthogonalSignatureCartan_val, orthogonalCompactLieEquiv_val]
  exact orthogonalCompactBasis_theta E I F K X.val

theorem orthogonalSignatureCartan_eq_neg_transpose
    (X : skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K)) :
    (orthogonalSignatureCartan E I F K X).val = -X.val.transpose := by
  have h := (mem_skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K) X.val).mp X.property
  rw [mem_skewAdjointMatricesSubmodule] at h
  have he := congrArg (fun M ↦ M * orthogonalSignatureMatrix E I F K) h
  change X.val.transpose * orthogonalSignatureMatrix E I F K * orthogonalSignatureMatrix E I F K =
    orthogonalSignatureMatrix E I F K * (-X.val) * orthogonalSignatureMatrix E I F K at he
  rw [Matrix.mul_assoc, orthogonalSignatureMatrix_square, Matrix.mul_one] at he
  rw [orthogonalSignatureCartan_val, he]
  simp

end ClassicalFPP.SectionSix
