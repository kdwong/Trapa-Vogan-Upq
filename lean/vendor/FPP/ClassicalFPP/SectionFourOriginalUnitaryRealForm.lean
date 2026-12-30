import ClassicalFPP.SectionFourOriginalRealConjugation

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 900000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ) (ε : Fin r → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "N" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ
local notation "D" => signedSymplecticSignMatrix ε
local notation "Q" => signedSymplecticCayleyMatrix ε
local notation "R" => signedSymplecticCayleyInverse ε

include hε

private theorem cayley_conjugate_left :
    R * (Q).map conj =
      Matrix.fromBlocks 0 ((Complex.I / 2) • D) ((2 * Complex.I) • D) 0 := by
  have hQ : (Q).map conj =
      Matrix.fromBlocks 1 ((Complex.I / 2) • D) (Complex.I • D) ((1 / 2 : ℂ) • (1 : M)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [signedSymplecticCayleyMatrix, signedSymplecticSignMatrix,
        Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.one_apply, hij, map_ofNat]
  rw [hQ]
  simp only [signedSymplecticCayleyInverse, Matrix.fromBlocks_multiply,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
    signedSymplecticSignMatrix_square ε hε]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, signedSymplecticSignMatrix, Matrix.diagonal_apply,
      Matrix.one_apply, hij, Complex.ext_iff] <;> ring

private theorem cayley_conjugate_right :
    (R).map conj * Q =
      Matrix.fromBlocks 0 ((-Complex.I / 2) • D) ((-2 * Complex.I) • D) 0 := by
  have hR : (R).map conj =
      Matrix.fromBlocks ((1 / 2 : ℂ) • (1 : M))
        ((-Complex.I / 2) • D) (-Complex.I • D) 1 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [signedSymplecticCayleyInverse, signedSymplecticSignMatrix,
        Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.one_apply, hij, map_ofNat]
  rw [hR]
  simp only [signedSymplecticCayleyMatrix, Matrix.fromBlocks_multiply,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
    signedSymplecticSignMatrix_square ε hε]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, signedSymplecticSignMatrix, Matrix.diagonal_apply,
      Matrix.one_apply, hij, Complex.ext_iff] <;> ring

private theorem cayley_conjugate_diagonal (T : M) :
    R * (Q * (symplecticLevi T).val * R).map conj * Q =
      (symplecticLevi (-D * T.conjTranspose * D)).val := by
  rw [Matrix.map_mul, Matrix.map_mul]
  have he : R * ((Q).map conj * (symplecticLevi T).val.map conj *
      (R).map conj) * Q =
      (R * (Q).map conj) * (symplecticLevi T).val.map conj *
        ((R).map conj * Q) := by simp only [Matrix.mul_assoc]
  rw [he, cayley_conjugate_left r ε hε, cayley_conjugate_right r ε hε]
  have hT : (symplecticLevi T).val.map conj =
      Matrix.fromBlocks (T.map conj) 0 0 (-(T.map conj).transpose) := by
    ext (i | i) (j | j) <;> simp [symplecticLevi, symplecticLeviMatrix, Matrix.fromBlocks]
  rw [hT]
  change _ = Matrix.fromBlocks (-D * T.conjTranspose * D) 0 0
    (-(-D * T.conjTranspose * D).transpose)
  simp only [Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
    zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have htD : (D).transpose = D := Matrix.diagonal_transpose _
  have htT : (T.map conj).transpose = T.conjTranspose := rfl
  have h1 : (2 * Complex.I) * (Complex.I / 2) = (-1 : ℂ) := by norm_num [Complex.ext_iff]
  have h2 : (-Complex.I / 2) * (2 * Complex.I) = (1 : ℂ) := by norm_num [Complex.ext_iff]
  have h3 : (-2 * Complex.I) * (Complex.I / 2) = (1 : ℂ) := by norm_num [Complex.ext_iff]
  simp [Matrix.fromBlocks_inj, Matrix.transpose_mul, Matrix.transpose_neg, htD, htT,
    Matrix.transpose_conjTranspose, smul_smul, h1, h2, h3, Matrix.mul_assoc] <;> rfl

variable (c : Fin r → ℝ) (a : ℝ) (ha : a ≠ 0) (hc : ∀ i, c i = a * ε i)

/-- The original real conjugation becomes the standard unitary real form
under the full original defining Lie equivalence. -/
theorem originalPositiveLeviLieEquiv_conjugation (Y : originalRotationLeviLie r c) :
    originalPositiveLeviLieEquiv r c ε hε a ha hc
        (originalRotationLeviConjugation r c Y) =
      -D * (originalPositiveLeviLieEquiv r c ε hε a ha hc Y).conjTranspose * D := by
  let T := originalPositiveLeviLieEquiv r c ε hε a ha hc Y
  have h := congrArg (fun Z : LieAlgebra.Symplectic.sp (Fin r) ℂ ↦ Z.val)
    (originalPositiveLeviLieEquiv_Levi r c ε hε a ha hc Y)
  change (signedSymplecticCayley ε hε (symplecticComplexification Y.val)).val = (symplecticLevi T).val at h
  rw [signedSymplecticCayley_apply] at h
  have hr : (symplecticComplexification Y.val).val = Q * (symplecticLevi T).val * R := by
    calc
      _ = (Q * R) * (symplecticComplexification Y.val).val * (Q * R) := by
        rw [signedSymplecticCayley_mul_inverse ε hε]
        simp
      _ = Q * (R * (symplecticComplexification Y.val).val * Q) * R := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]
  change (originalSignedSymplecticCoordinates r ε hε
    (complexificationConjugation (LieAlgebra.Symplectic.sp (Fin r) ℝ) Y.val)).val.toBlocks₁₁ = _
  change (signedSymplecticCayley ε hε (symplecticComplexification
    (complexificationConjugation (LieAlgebra.Symplectic.sp (Fin r) ℝ) Y.val))).val.toBlocks₁₁ = _
  rw [signedSymplecticCayley_apply, symplecticComplexification_conjugation, hr,
    cayley_conjugate_diagonal r ε hε T]
  rfl

omit hε in
theorem originalPositiveFactorLieEquiv_conjugation (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (Y : originalRotationLeviLie (p + q) (compactFactorSignedLevel p q a)) :
    originalPositiveFactorLieEquiv p q a ha
        (originalRotationLeviConjugation (p + q) (compactFactorSignedLevel p q a) Y) =
      -signedSymplecticSignMatrix (compactFactorSigns p q) *
        (originalPositiveFactorLieEquiv p q a ha Y).conjTranspose *
          signedSymplecticSignMatrix (compactFactorSigns p q) :=
  originalPositiveLeviLieEquiv_conjugation (p + q) (compactFactorSigns p q)
    (compactFactorSigns_square p q) (compactFactorSignedLevel p q a) a (ne_of_gt ha)
    (compactFactorSignedLevel_eq_mul_sign p q a) Y

end ClassicalFPP.SectionFour
