import ClassicalFPP.SectionFourUnitaryInducingCharacter
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix WithConv
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  (C : UnitaryMatrixCoordinates F) {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- Evaluating the original compact coordinate matrix gives the prescribed
two invertible compact blocks in their fixed order. -/
theorem unitaryCompactCoordinateMatrix_eval (f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) :
    C.compactCoordinateMatrix.map f = unitaryBlockDiagonal
      ((C.compact.points (toConv f)).1 : Matrix (Fin p) (Fin p) ℂ)
      ((C.compact.points (toConv f)).2 : Matrix (Fin q) (Fin q) ℂ) := by
  apply Matrix.ext
  intro i j
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      simp only [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal,
        Matrix.map_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₁]
      exact (C.compact.topEvaluation (toConv f) a b).symm
    | inr b =>
      simp [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal,
        Matrix.map_apply, Matrix.submatrix_apply, hi, hj]
  | inr a =>
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      simp [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal,
        Matrix.map_apply, Matrix.submatrix_apply, hi, hj]
    | inr b =>
      simp only [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal,
        Matrix.map_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₂₂]
      exact (C.compact.bottomEvaluation (toConv f) a b).symm

/-- The original complex compact block matrix has nonzero determinant. -/
theorem unitaryCompactCoordinateMatrix_det_ne_zero (f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) :
    (C.compactCoordinateMatrix.map f).det ≠ 0 := by
  rw [unitaryCompactCoordinateMatrix_eval, unitaryBlockDiagonal,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp (C.compact.points (toConv f)).1.isUnit).ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp (C.compact.points (toConv f)).2.isUnit).ne_zero

/-- Evaluation of the split coordinate matrix is the actual conjugate of
the original compact matrix by the prescribed split basis. -/
theorem unitarySplitCompactMatrix_eval (s : Matrix.GeneralLinearGroup (Fin (p + q)) ℂ)
    (f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) :
    (C.splitCompactMatrix s).map f = (s⁻¹ : UnitaryMatrixLie p q) *
      C.compactCoordinateMatrix.map f * (s : UnitaryMatrixLie p q) := by
  have hc (T : UnitaryMatrixLie p q) :
      (T.map (algebraMap ℂ (ℂ ⊗[ℝ] A₀))).map f = T := by
    apply Matrix.ext
    intro i j
    exact f.commutes (T i j)
  rw [UnitaryMatrixCoordinates.splitCompactMatrix, Matrix.map_mul, Matrix.map_mul, hc, hc]
  rw [Matrix.GeneralLinearGroup.coe_inv]

/-- The quotient equations make the original split compact matrix diagonal. -/
theorem unitaryInducingCartanMatrix_diagonal (Q : C.BlockInductionCoordinates d B D)
    (k : D →ₐ[ℂ] ℂ) :
    (C.splitCompactMatrix Q.splitBasis).map
        (k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom) =
      Matrix.diagonal (unitaryInducingCartanCoordinate Q k) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, unitaryInducingCartanCoordinate,
      AlgHom.comp_apply]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hij]
    change k ((Q.cartanRestriction.comp Q.restriction)
      (C.splitCompactMatrix Q.splitBasis i j)) = 0
    have hq : (Q.cartanRestriction.comp Q.restriction)
        (C.splitCompactMatrix Q.splitBasis i j) = 0 := by
      change C.splitCompactMatrix Q.splitBasis i j ∈
        RingHom.ker (Q.cartanRestriction.comp Q.restriction).toAlgHom.toRingHom
      rw [Q.cartanRestriction_kernel]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, j, hij, rfl⟩)
    rw [hq, map_zero]

/-- Every original compact split coordinate is nonzero, so all integral
character powers and their products are legitimate on the actual Cartan. -/
theorem unitaryInducingCartanCoordinate_ne_zero (Q : C.BlockInductionCoordinates d B D)
    (k : D →ₐ[ℂ] ℂ) (i : Fin (p + q)) : unitaryInducingCartanCoordinate Q k i ≠ 0 := by
  let f := k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom
  have hdet : ((C.splitCompactMatrix Q.splitBasis).map f).det ≠ 0 := by
    have hs : (Q.splitBasis : UnitaryMatrixLie p q).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit).ne_zero
    have hinv : ((Q.splitBasis : UnitaryMatrixLie p q)⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hs
    rw [unitarySplitCompactMatrix_eval, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hinv (unitaryCompactCoordinateMatrix_det_ne_zero C f)) hs
  rw [unitaryInducingCartanMatrix_diagonal, Matrix.det_diagonal] at hdet
  exact (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)

end ClassicalFPP.SectionFour
