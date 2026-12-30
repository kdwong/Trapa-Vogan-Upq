import ClassicalFPP.SectionFourOriginalPositiveDefiningAction

noncomputable section
open Matrix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "M" => Matrix (Fin r) (Fin r) ℂ

def signedCompactPositiveProjector (ε : Fin r → ℝ) : M :=
  Matrix.diagonal (fun i ↦ (1 + (ε i : ℂ)) / 2)

def signedCompactNegativeProjector (ε : Fin r → ℝ) : M :=
  Matrix.diagonal (fun i ↦ (1 - (ε i : ℂ)) / 2)

def signedCompactCompression (ε : Fin r → ℝ) (U : Matrix.GeneralLinearGroup (Fin r) ℂ) : M :=
  U.val * signedCompactPositiveProjector r ε + (U⁻¹).val.transpose * signedCompactNegativeProjector r ε

private theorem unsignedInverse_signedEigen (ε : Fin r → ℝ) (x : Fin r → ℂ) :
    symplecticCayleyInverse (Fin r) *ᵥ signedRotationEigenEmbedding r ε x =
      Sum.elim (signedCompactPositiveProjector r ε *ᵥ x)
        ((2 * Complex.I) • (signedCompactNegativeProjector r ε *ᵥ x)) := by
  ext (i | i) <;>
    simp [symplecticCayleyInverse, signedRotationEigenEmbedding,
      signedCompactPositiveProjector, signedCompactNegativeProjector,
      Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Function.comp_def] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private theorem scalarLevi_mulVec (U : Matrix.GeneralLinearGroup (Fin r) ℂ) (x y : Fin r → ℂ) :
    scalarSymplecticLeviMatrix U *ᵥ Sum.elim x y =
      Sum.elim (U.val *ᵥ x) ((U⁻¹).val.transpose *ᵥ y) := by
  ext (i | i) <;> simp [scalarSymplecticLeviMatrix, Matrix.fromBlocks_mulVec, Function.comp_def]

private theorem unsignedCayley_upper (x y : Fin r → ℂ) (i : Fin r) :
    (symplecticCayleyMatrix (Fin r) *ᵥ Sum.elim x y) (.inl i) = x i + (-Complex.I / 2) * y i := by
  simp [symplecticCayleyMatrix, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Function.comp_def]

theorem scalarCompactInverse_signedEigen_upper (ε : Fin r → ℝ)
    (U : Matrix.GeneralLinearGroup (Fin r) ℂ) (x : Fin r → ℂ) (i : Fin r) :
    (scalarCompactInverseMatrix U *ᵥ signedRotationEigenEmbedding r ε x) (.inl i) =
      (signedCompactCompression r ε U *ᵥ x) i := by
  have hP : scalarSymplecticCayleyMatrix (Fin r) ℂ = symplecticCayleyMatrix (Fin r) := by
    ext i j
    rfl
  have hR : scalarSymplecticCayleyInverse (Fin r) ℂ = symplecticCayleyInverse (Fin r) := by
    ext i j
    rfl
  rw [scalarCompactInverseMatrix_apply, hP, hR]
  simp only [← Matrix.mulVec_mulVec]
  rw [unsignedInverse_signedEigen, scalarLevi_mulVec, unsignedCayley_upper, Matrix.mulVec_smul]
  simp only [signedCompactCompression, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring_nf
  norm_num [Complex.I_sq]

theorem compactFactorPositiveProjector_blocks (p q : ℕ) :
    compactFactorMatrixBlocks p q ℂ (signedCompactPositiveProjector (p + q) (compactFactorSigns p q)) =
      Matrix.fromBlocks 1 0 0 0 := by
  ext (i | i) (j | j) <;>
    simp [compactFactorMatrixBlocks, Matrix.reindexAlgEquiv, Matrix.reindex,
      signedCompactPositiveProjector, Matrix.diagonal_apply, compactFactorSigns,
      compactFactorSignedLevel, Matrix.fromBlocks, Matrix.one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] <;>
    (intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)

theorem compactFactorNegativeProjector_blocks (p q : ℕ) :
    compactFactorMatrixBlocks p q ℂ (signedCompactNegativeProjector (p + q) (compactFactorSigns p q)) =
      Matrix.fromBlocks 0 0 0 1 := by
  ext (i | i) (j | j) <;>
    simp [compactFactorMatrixBlocks, Matrix.reindexAlgEquiv, Matrix.reindex,
      signedCompactNegativeProjector, Matrix.diagonal_apply, compactFactorSigns,
      compactFactorSignedLevel, Matrix.fromBlocks, Matrix.one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl] <;>
    (intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)

theorem signedCompactCompression_blocks (p q : ℕ)
    (U : Matrix.GeneralLinearGroup (Fin (p + q)) ℂ)
    (A : Matrix.GeneralLinearGroup (Fin p) ℂ) (D : Matrix.GeneralLinearGroup (Fin q) ℂ)
    (h : Units.map (compactFactorMatrixBlocks p q ℂ).toMonoidHom U = compactBlockDiagonalUnit A D) :
    compactFactorMatrixBlocks p q ℂ (signedCompactCompression (p + q) (compactFactorSigns p q) U) =
      Matrix.fromBlocks A.val 0 0 (D⁻¹).val.transpose := by
  let e := compactFactorMatrixBlocks p q ℂ
  have hu : e U.val = Matrix.fromBlocks A.val 0 0 D.val := congrArg Units.val h
  have hv : e (U⁻¹).val.transpose =
      Matrix.fromBlocks (A⁻¹).val.transpose 0 0 (D⁻¹).val.transpose := by
    have hi := congrArg (fun g : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ ↦ (g⁻¹).val.transpose) h
    change (e (U⁻¹).val).transpose =
      (Matrix.fromBlocks (A⁻¹).val 0 0 (D⁻¹).val).transpose at hi
    change (e (U⁻¹).val).transpose = _
    simpa only [Matrix.fromBlocks_transpose, Matrix.transpose_zero] using hi
  change e (U.val * signedCompactPositiveProjector (p + q) (compactFactorSigns p q) +
    (U⁻¹).val.transpose * signedCompactNegativeProjector (p + q) (compactFactorSigns p q)) = _
  rw [map_add, map_mul, map_mul, hu, hv,
    compactFactorPositiveProjector_blocks, compactFactorNegativeProjector_blocks]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

end ClassicalFPP.SectionFour
