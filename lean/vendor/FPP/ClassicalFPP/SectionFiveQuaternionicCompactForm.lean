import ClassicalFPP.SectionFourScalarCompactInverse

/-! The extra quaternionic alternating form in the existing complex unitary coordinates. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFive

variable {I S : Type*} [Fintype I] [LinearOrder I] [CommRing S] [Algebra ℂ S]
local notation "M" => Matrix I I S

theorem scalarSymplecticCayley_quaternionic_form (F : M) :
    scalarSymplecticCayley (Matrix.fromBlocks F 0 0 (-F)) =
      Matrix.fromBlocks 0 ((-Complex.I / 2) • F) ((2 * Complex.I) • F) 0 := by
  have h1 : (1 : Matrix I I ℂ).map (algebraMap ℂ S) = (1 : M) :=
    Matrix.map_one _ (map_zero (algebraMap ℂ S)) (map_one (algebraMap ℂ S))
  have hc (c : ℂ) : (c • (1 : Matrix I I ℂ)).map (algebraMap ℂ S) = c • (1 : M) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, Algebra.smul_def, hij]
  simp only [scalarSymplecticCayley_apply, scalarSymplecticCayleyMatrix,
    scalarSymplecticCayleyInverse, symplecticCayleyMatrix, symplecticCayleyInverse,
    Matrix.fromBlocks_map, h1, hc, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> norm_num [Complex.ext_iff]

theorem unitary_upper_preserves_quaternionic_form
    (A : Matrix.GeneralLinearGroup I S) (F : M)
    (h : scalarCompactInverseMatrix A * Matrix.fromBlocks F 0 0 (-F) *
      (scalarCompactInverseMatrix A).transpose = Matrix.fromBlocks F 0 0 (-F)) :
    A.val * F * A.val.transpose = F := by
  let X := scalarCompactInverseMatrix A
  change X * Matrix.fromBlocks F 0 0 (-F) * X.transpose = Matrix.fromBlocks F 0 0 (-F) at h
  have hO : X.transpose * X = 1 := scalarCompactInverseMatrix_orthogonal A
  have he : X * Matrix.fromBlocks F 0 0 (-F) = Matrix.fromBlocks F 0 0 (-F) * X := by
    have hh := congrArg (fun Y ↦ Y * X) h
    simpa only [Matrix.mul_assoc, hO, Matrix.mul_one] using hh
  have hh := congrArg (scalarSymplecticCayley (I := I) (S := S)) he
  rw [map_mul, map_mul, scalarCompactInverseMatrix_cayley,
    scalarSymplecticCayley_quaternionic_form] at hh
  have hb := congrArg Matrix.toBlocks₁₂ hh
  have hc : (-Complex.I / 2) • (A.val * F) =
      (-Complex.I / 2) • (F * (A⁻¹).val.transpose) := by
    simpa only [scalarSymplecticLeviMatrix, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_smul, Matrix.smul_mul] using hb
  have hm := smul_right_injective (Matrix I I S) (by norm_num : (-Complex.I / 2 : ℂ) ≠ 0) hc
  calc
    A.val * F * A.val.transpose = F * ((A⁻¹).val.transpose * A.val.transpose) := by
      rw [hm, Matrix.mul_assoc]
    _ = F := by rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one, Matrix.mul_one]

end ClassicalFPP.SectionFive
