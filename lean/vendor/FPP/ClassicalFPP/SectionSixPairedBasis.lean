import ClassicalFPP.SectionSixNilradical

/-! Explicit paired isotropic bases in each compact orthogonal row. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable (E I : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

/-- A compact row consists of its unpaired coordinates and paired coordinates. -/
abbrev CompactRowIndex := E ⊕ (I ⊕ I)

def compactRowOpposite : CompactRowIndex E I → CompactRowIndex E I
  | .inl e => .inl e
  | .inr (.inl i) => .inr (.inr i)
  | .inr (.inr i) => .inr (.inl i)

theorem compactRowOpposite_involutive : Function.Involutive (compactRowOpposite E I) := by
  rintro (e | i | i) <;> rfl

def compactPairBasis : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 1 ((1 / 2 : ℂ) • 1) (Complex.I • 1) ((-Complex.I / 2) • 1)

def compactPairBasisInverse : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks ((1 / 2 : ℂ) • 1) ((-Complex.I / 2) • 1) 1 (Complex.I • 1)

theorem compactPairBasis_inverse_mul : compactPairBasisInverse I * compactPairBasis I = 1 := by
  simp only [compactPairBasisInverse, compactPairBasis, Matrix.fromBlocks_multiply,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    <;> split_ifs <;> ring_nf <;> norm_num [Complex.I_sq]

theorem compactPairBasis_mul_inverse : compactPairBasis I * compactPairBasisInverse I = 1 := by
  simp only [compactPairBasisInverse, compactPairBasis, Matrix.fromBlocks_multiply,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    <;> split_ifs <;> ring_nf <;> norm_num [Complex.I_sq]

theorem compactPairBasis_congruence :
    (compactPairBasis I).transpose * compactPairBasis I = LieAlgebra.Orthogonal.JD I ℂ := by
  simp only [compactPairBasis, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.fromBlocks_multiply, smul_mul_assoc, mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  ext i j
  cases i <;> cases j <;>
    simp [LieAlgebra.Orthogonal.JD, Matrix.fromBlocks, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    <;> split_ifs <;> ring_nf <;> norm_num [Complex.I_sq]

def compactRowBasis : Matrix (CompactRowIndex E I) (CompactRowIndex E I) ℂ :=
  Matrix.fromBlocks 1 0 0 (compactPairBasis I)

def compactRowBasisInverse : Matrix (CompactRowIndex E I) (CompactRowIndex E I) ℂ :=
  Matrix.fromBlocks 1 0 0 (compactPairBasisInverse I)

theorem compactRowBasis_inverse_mul : compactRowBasisInverse E I * compactRowBasis E I = 1 := by
  simp [compactRowBasisInverse, compactRowBasis, Matrix.fromBlocks_multiply,
    compactPairBasis_inverse_mul, Matrix.fromBlocks_one]

theorem compactRowBasis_mul_inverse : compactRowBasis E I * compactRowBasisInverse E I = 1 := by
  simp [compactRowBasisInverse, compactRowBasis, Matrix.fromBlocks_multiply,
    compactPairBasis_mul_inverse, Matrix.fromBlocks_one]

theorem compactRowPairingMatrix :
    orthogonalPairingMatrix (compactRowOpposite E I) =
      Matrix.fromBlocks (1 : Matrix E E ℂ) 0 0 (LieAlgebra.Orthogonal.JD I ℂ) := by
  ext (e | i | i) (f | j | j) <;>
    simp [orthogonalPairingMatrix, compactRowOpposite, LieAlgebra.Orthogonal.JD,
      Matrix.fromBlocks, Matrix.one_apply, eq_comm]

theorem compactRowBasis_congruence :
    (compactRowBasis E I).transpose * compactRowBasis E I =
      orthogonalPairingMatrix (compactRowOpposite E I) := by
  rw [compactRowPairingMatrix]
  simp [compactRowBasis, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    compactPairBasis_congruence]

end ClassicalFPP.SectionSix
