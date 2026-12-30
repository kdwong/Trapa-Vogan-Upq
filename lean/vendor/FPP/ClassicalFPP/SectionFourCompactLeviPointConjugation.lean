import ClassicalFPP.SectionFourOriginalNativeCompactAction
import ClassicalFPP.SectionFourOriginalPairConjugation

/-! The compact real involution on the actual full defining matrix points. -/

noncomputable section
open Matrix WithConv
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem scalarCayley_conjugate_left (r : ℕ) :
    scalarSymplecticCayleyInverse (Fin r) ℂ *
      (scalarSymplecticCayleyMatrix (Fin r) ℂ).map conj =
    Matrix.fromBlocks 0 ((Complex.I / 2) • (1 : Matrix (Fin r) (Fin r) ℂ))
      ((2 * Complex.I) • (1 : Matrix (Fin r) (Fin r) ℂ)) 0 := by
  have hQ : (scalarSymplecticCayleyMatrix (Fin r) ℂ).map conj =
      Matrix.fromBlocks 1 ((Complex.I / 2) • (1 : Matrix (Fin r) (Fin r) ℂ))
        (Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) ((1 / 2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [scalarSymplecticCayleyMatrix, symplecticCayleyMatrix, Matrix.fromBlocks,
        Matrix.one_apply, hij, map_ofNat]
  rw [hQ]
  change symplecticCayleyInverse (Fin r) *
    Matrix.fromBlocks 1 ((Complex.I / 2) • (1 : Matrix (Fin r) (Fin r) ℂ))
      (Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) ((1 / 2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) = _
  simp only [symplecticCayleyInverse, Matrix.fromBlocks_multiply, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, hij, Complex.ext_iff] <;> ring

private theorem scalarCayley_conjugate_right (r : ℕ) :
    (scalarSymplecticCayleyInverse (Fin r) ℂ).map conj *
      scalarSymplecticCayleyMatrix (Fin r) ℂ =
    Matrix.fromBlocks 0 ((-Complex.I / 2) • (1 : Matrix (Fin r) (Fin r) ℂ))
      ((-2 * Complex.I) • (1 : Matrix (Fin r) (Fin r) ℂ)) 0 := by
  have hR : (scalarSymplecticCayleyInverse (Fin r) ℂ).map conj =
      Matrix.fromBlocks ((1 / 2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))
        ((-Complex.I / 2) • (1 : Matrix (Fin r) (Fin r) ℂ))
        (-Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) 1 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [scalarSymplecticCayleyInverse, symplecticCayleyInverse, Matrix.fromBlocks,
        Matrix.one_apply, hij, map_ofNat]
  rw [hR]
  change Matrix.fromBlocks ((1 / 2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))
    ((-Complex.I / 2) • (1 : Matrix (Fin r) (Fin r) ℂ))
      (-Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)) 1 * symplecticCayleyMatrix (Fin r) = _
  simp only [symplecticCayleyMatrix, Matrix.fromBlocks_multiply, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.one_apply, hij, Complex.ext_iff] <;> ring

theorem scalarCompactInverseMatrix_conjugate_upper {r : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin r) ℂ) :
    (scalarSymplecticCayley ((scalarCompactInverseMatrix U).map conj)).toBlocks₁₁ =
      (U⁻¹).val.conjTranspose := by
  rw [scalarSymplecticCayley_apply, scalarCompactInverseMatrix_apply,
    Matrix.map_mul, Matrix.map_mul]
  have he : scalarSymplecticCayleyInverse (Fin r) ℂ *
      ((scalarSymplecticCayleyMatrix (Fin r) ℂ).map conj *
        (scalarSymplecticLeviMatrix U).map conj *
          (scalarSymplecticCayleyInverse (Fin r) ℂ).map conj) *
        scalarSymplecticCayleyMatrix (Fin r) ℂ =
      (scalarSymplecticCayleyInverse (Fin r) ℂ *
        (scalarSymplecticCayleyMatrix (Fin r) ℂ).map conj) *
        (scalarSymplecticLeviMatrix U).map conj *
          ((scalarSymplecticCayleyInverse (Fin r) ℂ).map conj *
            scalarSymplecticCayleyMatrix (Fin r) ℂ) := by simp only [Matrix.mul_assoc]
  rw [he, scalarCayley_conjugate_left, scalarCayley_conjugate_right]
  have hl : (scalarSymplecticLeviMatrix U).map conj =
      Matrix.fromBlocks (U.val.map conj) 0 0 ((U⁻¹).val.conjTranspose) := by
    ext (i | i) (j | j) <;> simp [scalarSymplecticLeviMatrix, Matrix.fromBlocks]
  rw [hl]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.toBlocks_fromBlocks₁₁]
  have hz : (-2 * Complex.I) * (Complex.I / 2) = (1 : ℂ) := by norm_num [Complex.ext_iff]
  rw [hz, one_smul]

/-- The original compact real involution is inverse conjugate transpose
on its actual general linear defining matrix. -/
theorem originalCompactLeviPointUnit_conjugation (r : ℕ) (c : Fin r → ℝ)
    (k : WithConv ((ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c) →ₐ[ℂ] ℂ)) :
    (originalCompactLeviPointUnit r c
      ((CoordinateConjugation.complexification (compactLeviCoordinateAlgebra r c)).point k).ofConv).val =
      ((originalCompactLeviPointUnit r c k.ofConv)⁻¹).val.conjTranspose := by
  have he : (compactLeviComplexDefiningMatrix r c).map
      ((CoordinateConjugation.complexification (compactLeviCoordinateAlgebra r c)).point k).ofConv =
      ((compactLeviComplexDefiningMatrix r c).map k.ofConv).map conj := by
    ext i j
    change conj (k.ofConv ((CoordinateConjugation.complexification
      (compactLeviCoordinateAlgebra r c)).equiv
        ((1 : ℂ) ⊗ₜ[ℝ] compactLeviGenericMatrix r c i j))) =
      conj (k.ofConv ((1 : ℂ) ⊗ₜ[ℝ] compactLeviGenericMatrix r c i j))
    rw [CoordinateConjugation.complexification_tmul, map_one]
  rw [originalCompactLeviPoint_defining_matrix, originalCompactLeviPoint_defining_matrix] at he
  have hc := congrArg (fun X ↦ (scalarSymplecticCayley X).toBlocks₁₁) he
  rw [scalarCompactInverseMatrix_cayley, scalarCompactInverseMatrix_conjugate_upper] at hc
  exact hc

end ClassicalFPP.SectionFour
