import ClassicalFPP.SectionSixUnitaryGroups
import Mathlib.Algebra.Lie.Prod

/-! Separation of the zero rotation space from the positive rotation spaces. -/

noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

def realLieCentralizer {L : Type*} [LieRing L] [LieAlgebra ℝ L] (T : L) : LieSubalgebra ℝ L where
  carrier := {X | ⁅T, X⁆ = 0}
  zero_mem' := lie_zero T
  add_mem' := by
    intro X Y hX hY
    change ⁅T, X + Y⁆ = 0
    rw [lie_add, hX, hY, add_zero]
  smul_mem' := by
    intro a X hX
    change ⁅T, a • X⁆ = 0
    rw [lie_smul, hX, smul_zero]
  lie_mem' := by
    intro X Y hX hY
    change ⁅T, ⁅X, Y⁆⁆ = 0
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]

variable {Z J : Type*} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]

def zeroRotationExtension (T : Matrix J J ℝ) : Matrix (Z ⊕ J) (Z ⊕ J) ℝ :=
  Matrix.fromBlocks 0 0 0 T

def orthogonalMatrixCentralizer (D T : Matrix J J ℝ) : LieSubalgebra ℝ (Matrix J J ℝ) :=
  skewAdjointMatricesLieSubalgebra D ⊓ realLieCentralizer T

theorem commute_zeroRotationExtension_iff (T S : Matrix J J ℝ)
    (hTS : T * S = 1) (hST : S * T = 1) (M : Matrix (Z ⊕ J) (Z ⊕ J) ℝ) :
    Commute M (zeroRotationExtension (Z := Z) T) ↔
      M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0 ∧ Commute M.toBlocks₂₂ T := by
  constructor
  · intro hM
    have he : Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
        Matrix.fromBlocks 0 0 0 T =
        Matrix.fromBlocks 0 0 0 T *
          Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
      rw [Matrix.fromBlocks_toBlocks]
      exact hM.eq
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at he
    have hB : M.toBlocks₁₂ * T = 0 := by
      simpa using congrArg Matrix.toBlocks₁₂ he
    have hC : T * M.toBlocks₂₁ = 0 := by
      simpa using (congrArg Matrix.toBlocks₂₁ he).symm
    have hE : Commute M.toBlocks₂₂ T := by
      change M.toBlocks₂₂ * T = T * M.toBlocks₂₂
      simpa using congrArg Matrix.toBlocks₂₂ he
    have hB' : M.toBlocks₁₂ = 0 := by
      simpa only [Matrix.mul_assoc, hTS, Matrix.mul_one, Matrix.zero_mul] using
        congrArg (fun N ↦ N * S) hB
    have hC' : M.toBlocks₂₁ = 0 := by
      simpa only [← Matrix.mul_assoc, hST, Matrix.one_mul, Matrix.mul_zero] using
        congrArg (fun N ↦ S * N) hC
    exact ⟨hB', hC', hE⟩
  · rintro ⟨hB, hC, hE⟩
    have hd : M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
      rw [← hB, ← hC, Matrix.fromBlocks_toBlocks]
    rw [hd]
    change Matrix.fromBlocks _ 0 0 _ * Matrix.fromBlocks 0 0 0 T =
      Matrix.fromBlocks 0 0 0 T * Matrix.fromBlocks _ 0 0 _
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero, hE.eq]

theorem zeroRotationExtension_decomposition (T S : Matrix J J ℝ)
    (hTS : T * S = 1) (hST : S * T = 1) (M : Matrix (Z ⊕ J) (Z ⊕ J) ℝ)
    (hM : Commute M (zeroRotationExtension (Z := Z) T)) :
    M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
  obtain ⟨hB, hC, _⟩ := (commute_zeroRotationExtension_iff T S hTS hST M).mp hM
  rw [← hB, ← hC, Matrix.fromBlocks_toBlocks]

theorem blockDiagonal_skewAdjoint_iff (D₀ A : Matrix Z Z ℝ) (D₁ E : Matrix J J ℝ) :
    Matrix.fromBlocks A 0 0 E ∈ skewAdjointMatricesLieSubalgebra (Matrix.fromBlocks D₀ 0 0 D₁) ↔
      A ∈ skewAdjointMatricesLieSubalgebra D₀ ∧ E ∈ skewAdjointMatricesLieSubalgebra D₁ := by
  simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (Matrix.fromBlocks A 0 0 E)ᵀ * Matrix.fromBlocks D₀ 0 0 D₁ =
      Matrix.fromBlocks D₀ 0 0 D₁ * -Matrix.fromBlocks A 0 0 E ↔
      Aᵀ * D₀ = D₀ * (-A) ∧ Eᵀ * D₁ = D₁ * (-E)
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add,
    add_zero, neg_zero, Matrix.fromBlocks_inj, and_true, true_and]

theorem blockDiagonal_preserves_form_iff (D₀ A : Matrix Z Z ℝ) (D₁ E : Matrix J J ℝ) :
    (Matrix.fromBlocks A 0 0 E)ᵀ * Matrix.fromBlocks D₀ 0 0 D₁ * Matrix.fromBlocks A 0 0 E =
        Matrix.fromBlocks D₀ 0 0 D₁ ↔
      Aᵀ * D₀ * A = D₀ ∧ Eᵀ * D₁ * E = D₁ := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.fromBlocks_inj, and_true, true_and]

def weightedRotationInverse {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ) :
    Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks 0 (Matrix.diagonal (fun i ↦ (c i)⁻¹))
    (-Matrix.diagonal (fun i ↦ (c i)⁻¹)) 0

theorem weightedRotation_mul_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℝ) (hc : ∀ i, c i ≠ 0) : weightedRotation c * weightedRotationInverse c = 1 := by
  simp only [weightedRotation, weightedRotationInverse, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.diagonal_mul_diagonal]
  have hd : Matrix.diagonal (fun i ↦ c i * (c i)⁻¹) = (1 : Matrix I I ℝ) := by
    exact congrArg Matrix.diagonal (funext (fun i ↦ mul_inv_cancel₀ (hc i)))
  rw [hd]
  simpa only [neg_zero] using (Matrix.fromBlocks_one : Matrix.fromBlocks (1 : Matrix I I ℝ) 0 0
    (1 : Matrix I I ℝ) = 1)

theorem weightedRotation_inverse_mul {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℝ) (hc : ∀ i, c i ≠ 0) : weightedRotationInverse c * weightedRotation c = 1 := by
  simp only [weightedRotation, weightedRotationInverse, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.diagonal_mul_diagonal]
  have hd : Matrix.diagonal (fun i ↦ (c i)⁻¹ * c i) = (1 : Matrix I I ℝ) := by
    exact congrArg Matrix.diagonal (funext (fun i ↦ inv_mul_cancel₀ (hc i)))
  rw [hd]
  simpa only [neg_zero] using (Matrix.fromBlocks_one : Matrix.fromBlocks (1 : Matrix I I ℝ) 0 0
    (1 : Matrix I I ℝ) = 1)

end ClassicalFPP.SectionSix
