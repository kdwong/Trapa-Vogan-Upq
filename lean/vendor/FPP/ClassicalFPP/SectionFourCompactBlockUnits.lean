import ClassicalFPP.SectionFourCompactLeviComplexPoints

noncomputable section
open Matrix

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I J S : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing S]
local notation "N" => Matrix (I ⊕ J) (I ⊕ J) S

theorem compactBlock_mul_top (X Y : N) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ + X.toBlocks₁₂ * Y.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]

theorem compactBlock_mul_bottom (X Y : N) :
    (X * Y).toBlocks₂₂ = X.toBlocks₂₁ * Y.toBlocks₁₂ + X.toBlocks₂₂ * Y.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂]

private theorem compactBlock_one_top : (1 : N).toBlocks₁₁ = 1 := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

private theorem compactBlock_one_bottom : (1 : N).toBlocks₂₂ = 1 := by
  ext i j
  simp [Matrix.toBlocks₂₂, Matrix.one_apply]

def compactBlockDiagonalUnit (A : Matrix.GeneralLinearGroup I S)
    (D : Matrix.GeneralLinearGroup J S) : Matrix.GeneralLinearGroup (I ⊕ J) S where
  val := Matrix.fromBlocks A.val 0 0 D.val
  inv := Matrix.fromBlocks (A⁻¹).val 0 0 (D⁻¹).val
  val_inv := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, A.mul_inv, D.mul_inv]
    exact Matrix.fromBlocks_one
  inv_val := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, A.inv_mul, D.inv_mul]
    exact Matrix.fromBlocks_one

/-- Both diagonal blocks of an invertible block diagonal matrix have
two-sided inverses, over every commutative coefficient ring. -/
def compactBlockTopUnit (U : Matrix.GeneralLinearGroup (I ⊕ J) S)
    (h12 : U.val.toBlocks₁₂ = 0) (h21 : U.val.toBlocks₂₁ = 0) :
    Matrix.GeneralLinearGroup I S where
  val := U.val.toBlocks₁₁
  inv := (U⁻¹).val.toBlocks₁₁
  val_inv := by
    have h := congrArg (fun X : N ↦ X.toBlocks₁₁) U.mul_inv
    rw [compactBlock_mul_top, h12, Matrix.zero_mul, add_zero, compactBlock_one_top] at h
    exact h
  inv_val := by
    have h := congrArg (fun X : N ↦ X.toBlocks₁₁) U.inv_mul
    rw [compactBlock_mul_top, h21, Matrix.mul_zero, add_zero, compactBlock_one_top] at h
    exact h

def compactBlockBottomUnit (U : Matrix.GeneralLinearGroup (I ⊕ J) S)
    (h12 : U.val.toBlocks₁₂ = 0) (h21 : U.val.toBlocks₂₁ = 0) :
    Matrix.GeneralLinearGroup J S where
  val := U.val.toBlocks₂₂
  inv := (U⁻¹).val.toBlocks₂₂
  val_inv := by
    have h := congrArg (fun X : N ↦ X.toBlocks₂₂) U.mul_inv
    rw [compactBlock_mul_bottom, h21, Matrix.zero_mul, zero_add, compactBlock_one_bottom] at h
    exact h
  inv_val := by
    have h := congrArg (fun X : N ↦ X.toBlocks₂₂) U.inv_mul
    rw [compactBlock_mul_bottom, h12, Matrix.mul_zero, zero_add, compactBlock_one_bottom] at h
    exact h

theorem compactBlockDiagonalUnit_reassemble (U : Matrix.GeneralLinearGroup (I ⊕ J) S)
    (h12 : U.val.toBlocks₁₂ = 0) (h21 : U.val.toBlocks₂₁ = 0) :
    compactBlockDiagonalUnit (compactBlockTopUnit U h12 h21)
      (compactBlockBottomUnit U h12 h21) = U := by
  apply Units.ext
  change Matrix.fromBlocks U.val.toBlocks₁₁ 0 0 U.val.toBlocks₂₂ = U.val
  rw [← h12, ← h21]
  exact Matrix.fromBlocks_toBlocks U.val

end ClassicalFPP.SectionFour
