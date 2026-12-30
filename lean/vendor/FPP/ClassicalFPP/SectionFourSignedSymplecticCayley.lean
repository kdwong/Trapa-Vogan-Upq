import ClassicalFPP.SectionFourOriginalEigenCoordinates
import ClassicalFPP.SectionFourSymplecticCartan

noncomputable section
open Matrix ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]
local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ

def signedSymplecticSignMatrix (ε : I → ℝ) : M := Matrix.diagonal (fun i ↦ (ε i : ℂ))

theorem signedSymplecticSignMatrix_square (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    signedSymplecticSignMatrix ε * signedSymplecticSignMatrix ε = 1 := by
  rw [signedSymplecticSignMatrix, Matrix.diagonal_mul_diagonal]
  have h : (fun i ↦ (ε i : ℂ) * (ε i : ℂ)) = fun _ ↦ (1 : ℂ) :=
    funext (fun i ↦ by exact_mod_cast hε i)
  rw [h]
  simp

def signedSymplecticCayleyMatrix (ε : I → ℝ) : N :=
  Matrix.fromBlocks 1 ((-Complex.I / 2) • signedSymplecticSignMatrix ε)
    (-Complex.I • signedSymplecticSignMatrix ε) ((1 / 2 : ℂ) • (1 : M))

def signedSymplecticCayleyInverse (ε : I → ℝ) : N :=
  Matrix.fromBlocks ((1 / 2 : ℂ) • (1 : M))
    ((Complex.I / 2) • signedSymplecticSignMatrix ε)
    (Complex.I • signedSymplecticSignMatrix ε) 1

theorem signedSymplecticCayley_mul_inverse (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    signedSymplecticCayleyMatrix ε * signedSymplecticCayleyInverse ε = 1 := by
  simp only [signedSymplecticCayleyMatrix, signedSymplecticCayleyInverse,
    Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one, signedSymplecticSignMatrix_square ε hε]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, signedSymplecticSignMatrix,
      Matrix.diagonal_apply, hij, Complex.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem signedSymplecticCayley_inverse_mul (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    signedSymplecticCayleyInverse ε * signedSymplecticCayleyMatrix ε = 1 := by
  simp only [signedSymplecticCayleyMatrix, signedSymplecticCayleyInverse,
    Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one, signedSymplecticSignMatrix_square ε hε]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, signedSymplecticSignMatrix,
      Matrix.diagonal_apply, hij, Complex.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

@[instance_reducible] def signedSymplecticCayleyInvertible (ε : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) : Invertible (signedSymplecticCayleyMatrix ε) :=
  invertibleOfLeftInverse _ _ (signedSymplecticCayley_inverse_mul ε hε)

theorem signedSymplecticCayley_nonsing_inv (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    (signedSymplecticCayleyMatrix ε)⁻¹ = signedSymplecticCayleyInverse ε :=
  Matrix.inv_eq_left_inv (signedSymplecticCayley_inverse_mul ε hε)

theorem signedSymplecticCayley_preserves_form (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    (signedSymplecticCayleyMatrix ε).transpose * Matrix.J I ℂ * signedSymplecticCayleyMatrix ε =
      Matrix.J I ℂ := by
  simp only [signedSymplecticCayleyMatrix, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.transpose_one, Matrix.transpose_smul,
    signedSymplecticSignMatrix, Matrix.diagonal_transpose, Matrix.transpose_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add]
  rw [show Matrix.diagonal (fun i ↦ (ε i : ℂ)) * Matrix.diagonal (fun i ↦ (ε i : ℂ)) = 1 from
    signedSymplecticSignMatrix_square ε hε]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, Matrix.diagonal_apply, hij,
      Complex.ext_iff] <;> ring

def signedSymplecticCayley (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) : sp ≃ₗ⁅ℂ⁆ sp :=
  (skewAdjointMatricesLieSubalgebraEquiv (Matrix.J I ℂ)
    (signedSymplecticCayleyMatrix ε) (signedSymplecticCayleyInvertible ε hε)).trans
      (LieEquiv.ofEq _ (LieAlgebra.Symplectic.sp I ℂ)
        (by rw [signedSymplecticCayley_preserves_form ε hε]; rfl))

theorem signedSymplecticCayley_apply (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) (X : sp) :
    (signedSymplecticCayley ε hε X).val =
      signedSymplecticCayleyInverse ε * X.val * signedSymplecticCayleyMatrix ε := by
  change ((signedSymplecticCayleyMatrix ε).lieConj (signedSymplecticCayleyInvertible ε hε)).symm X.val = _
  rw [Matrix.lieConj_symm_apply, signedSymplecticCayley_nonsing_inv ε hε]

theorem signedSymplecticCayley_diagonalizes_sign_rotation
    (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    signedSymplecticCayleyInverse ε *
        Matrix.fromBlocks 0 (-signedSymplecticSignMatrix ε) (signedSymplecticSignMatrix ε) 0 *
          signedSymplecticCayleyMatrix ε = Complex.I • symplecticBlockGrading I := by
  simp only [signedSymplecticCayleyMatrix, signedSymplecticCayleyInverse,
    symplecticBlockGrading, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add,
    signedSymplecticSignMatrix_square ε hε]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, signedSymplecticSignMatrix,
      Matrix.diagonal_apply, hij, Complex.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem weightedRotation_mul_sign_matrix (ε : I → ℝ) (a : ℝ) :
    (weightedRotation (fun i ↦ a * ε i)).map (algebraMap ℝ ℂ) =
      (a : ℂ) • Matrix.fromBlocks 0 (-signedSymplecticSignMatrix ε) (signedSymplecticSignMatrix ε) 0 := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [weightedRotation, signedSymplecticSignMatrix, Matrix.fromBlocks,
      Matrix.diagonal_apply, Complex.ofReal_mul, mul_ite, hij]

theorem signedSymplecticCayley_diagonalizes_rotation
    (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) (a : ℝ) :
    signedSymplecticCayleyInverse ε *
        (weightedRotation (fun i ↦ a * ε i)).map (algebraMap ℝ ℂ) *
          signedSymplecticCayleyMatrix ε = ((a : ℂ) * Complex.I) • symplecticBlockGrading I := by
  rw [weightedRotation_mul_sign_matrix, Matrix.mul_smul, Matrix.smul_mul,
    signedSymplecticCayley_diagonalizes_sign_rotation ε hε, smul_smul]

theorem signedSymplecticCayleyMatrix_mulVec (ε : Fin r → ℝ) (x : Fin r → ℂ) :
    signedSymplecticCayleyMatrix ε *ᵥ Sum.elim x 0 = signedRotationEigenEmbedding r ε x := by
  ext (i | i) <;>
    simp [signedSymplecticCayleyMatrix, Matrix.fromBlocks_mulVec, signedRotationEigenEmbedding,
      signedSymplecticSignMatrix, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.neg_mulVec, Function.comp_def,
      mul_assoc]

end ClassicalFPP.SectionFour
