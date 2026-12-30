import ClassicalFPP.SectionFourSymplecticNoncompact

/-! Symplectic coordinates for the negative-transpose Cartan involution. -/

noncomputable section
open scoped TensorProduct

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp I ℂ

def symplecticCayleyMatrix (I : Type*) [Fintype I] [LinearOrder I] :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 1 ((-Complex.I / 2) • (1 : Matrix I I ℂ))
    (-Complex.I • (1 : Matrix I I ℂ)) ((1 / 2 : ℂ) • (1 : Matrix I I ℂ))

def symplecticCayleyInverse (I : Type*) [Fintype I] [LinearOrder I] :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks ((1 / 2 : ℂ) • (1 : Matrix I I ℂ))
    ((Complex.I / 2) • (1 : Matrix I I ℂ)) (Complex.I • (1 : Matrix I I ℂ)) 1

theorem symplecticCayley_mul_inverse :
    symplecticCayleyMatrix I * symplecticCayleyInverse I = 1 := by
  simp only [symplecticCayleyMatrix, symplecticCayleyInverse, Matrix.fromBlocks_multiply,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, hij, Complex.ext_iff,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem symplecticCayley_inverse_mul :
    symplecticCayleyInverse I * symplecticCayleyMatrix I = 1 := by
  simp only [symplecticCayleyMatrix, symplecticCayleyInverse, Matrix.fromBlocks_multiply,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, hij, Complex.ext_iff,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

@[instance_reducible] def symplecticCayleyInvertible : Invertible (symplecticCayleyMatrix I) :=
  invertibleOfLeftInverse _ _ symplecticCayley_inverse_mul

theorem symplecticCayley_nonsing_inv :
    (symplecticCayleyMatrix I)⁻¹ = symplecticCayleyInverse I :=
  Matrix.inv_eq_left_inv symplecticCayley_inverse_mul

theorem symplecticCayley_preserves_form :
    (symplecticCayleyMatrix I).transpose * Matrix.J I ℂ * symplecticCayleyMatrix I =
      Matrix.J I ℂ := by
  simp only [symplecticCayleyMatrix, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, hij, Complex.ext_iff,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

def symplecticCayley : 𝔰𝔭 ≃ₗ⁅ℂ⁆ 𝔰𝔭 :=
  (skewAdjointMatricesLieSubalgebraEquiv (Matrix.J I ℂ)
    (symplecticCayleyMatrix I) symplecticCayleyInvertible).trans
      (LieEquiv.ofEq _ (LieAlgebra.Symplectic.sp I ℂ)
        (by rw [symplecticCayley_preserves_form]; rfl))

theorem symplecticCayley_apply (X : 𝔰𝔭) :
    (symplecticCayley X).val = symplecticCayleyInverse I * X.val * symplecticCayleyMatrix I := by
  change ((symplecticCayleyMatrix I).lieConj symplecticCayleyInvertible).symm X.val = _
  rw [Matrix.lieConj_symm_apply, symplecticCayley_nonsing_inv]

def symplecticBlockGrading (I : Type*) [Fintype I] [LinearOrder I] :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem symplecticCayley_diagonalizes_J :
    symplecticCayleyInverse I * Matrix.J I ℂ * symplecticCayleyMatrix I =
      Complex.I • symplecticBlockGrading I := by
  simp only [symplecticCayleyMatrix, symplecticCayleyInverse, Matrix.J,
    symplecticBlockGrading, Matrix.fromBlocks_multiply, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, hij, Complex.ext_iff,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem symplecticNegativeTranspose_eq_J_conjugation (X : 𝔰𝔭) :
    -X.val.transpose = Matrix.J I ℂ * X.val * (-Matrix.J I ℂ) := by
  have h := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at h
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  change X.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X.val) at h
  have he := congrArg (fun Y : N ↦ Y * Matrix.J I ℂ) h
  simpa [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.neg_mul] using he

theorem symplecticCayley_theta (X : 𝔰𝔭) :
    symplecticCayleyInverse I * (-X.val.transpose) * symplecticCayleyMatrix I =
      symplecticBlockGrading I * (symplecticCayley X).val * symplecticBlockGrading I := by
  rw [symplecticNegativeTranspose_eq_J_conjugation]
  have h := symplecticCayley_diagonalizes_J (I := I)
  have hmul :
      (symplecticCayleyInverse I * Matrix.J I ℂ * symplecticCayleyMatrix I) *
        (symplecticCayleyInverse I * X.val * symplecticCayleyMatrix I) *
          (symplecticCayleyInverse I * Matrix.J I ℂ * symplecticCayleyMatrix I) =
      symplecticCayleyInverse I * (Matrix.J I ℂ * X.val * Matrix.J I ℂ) *
        symplecticCayleyMatrix I := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (symplecticCayleyMatrix I)
      (symplecticCayleyInverse I), symplecticCayley_mul_inverse, Matrix.one_mul]
  have hneg : symplecticCayleyInverse I * (Matrix.J I ℂ * X.val * (-Matrix.J I ℂ)) *
      symplecticCayleyMatrix I =
    -(symplecticCayleyInverse I * (Matrix.J I ℂ * X.val * Matrix.J I ℂ) *
      symplecticCayleyMatrix I) := by simp only [Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg, ← hmul, h, symplecticCayley_apply]
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]

theorem symplecticBlockGrading_negative_iff (Y : N) :
    symplecticBlockGrading I * Y * symplecticBlockGrading I = -Y ↔
      Y.toBlocks₁₁ = 0 ∧ Y.toBlocks₂₂ = 0 := by
  rw [← Matrix.fromBlocks_toBlocks Y]
  simp only [symplecticBlockGrading, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, neg_zero, neg_neg, zero_add, add_zero,
    Matrix.fromBlocks_inj, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  constructor
  · rintro ⟨hA, _, _, hD⟩
    constructor
    · have hz : (2 : ℂ) • Y.toBlocks₁₁ = 0 := calc
        _ = Y.toBlocks₁₁ + Y.toBlocks₁₁ := two_smul _ _
        _ = -Y.toBlocks₁₁ + Y.toBlocks₁₁ := congrArg (· + Y.toBlocks₁₁) hA
        _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    · have hz : (2 : ℂ) • Y.toBlocks₂₂ = 0 := calc
        _ = Y.toBlocks₂₂ + Y.toBlocks₂₂ := two_smul _ _
        _ = -Y.toBlocks₂₂ + Y.toBlocks₂₂ := congrArg (· + Y.toBlocks₂₂) hD
        _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · rintro ⟨hA, hD⟩
    simp [hA, hD]

theorem symplecticCayley_noncompact_iff (X : 𝔰𝔭) :
    X.val.transpose = X.val ↔ symplecticCayley X ∈ symplecticNoncompactSpace I := by
  change X.val.transpose = X.val ↔
    (symplecticCayley X).val.toBlocks₁₁ = 0 ∧ (symplecticCayley X).val.toBlocks₂₂ = 0
  rw [← symplecticBlockGrading_negative_iff, ← symplecticCayley_theta, symplecticCayley_apply]
  have hi : Function.Injective (fun Z : N ↦ symplecticCayleyInverse I * Z *
      symplecticCayleyMatrix I) := by
    intro U V h
    have he := congrArg (fun Z : N ↦ symplecticCayleyMatrix I * Z * symplecticCayleyInverse I) h
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (symplecticCayleyMatrix I)
      (symplecticCayleyInverse I), symplecticCayley_mul_inverse, Matrix.one_mul,
      symplecticCayley_inverse_mul, Matrix.mul_one] using he
  constructor
  · intro h
    rw [h, Matrix.mul_neg, Matrix.neg_mul]
  · intro h
    apply neg_injective
    apply hi
    simpa only [Matrix.mul_neg, Matrix.neg_mul] using h

end ClassicalFPP.SectionFour
