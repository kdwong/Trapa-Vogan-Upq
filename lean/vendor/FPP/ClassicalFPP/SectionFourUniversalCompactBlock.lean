import ClassicalFPP.SectionFourScalarSymplecticCoordinates
import ClassicalFPP.SectionFourCompactDefiningRepresentation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints

/-! The general-linear block of the universal compact symplectic matrix. -/

noncomputable section
open Matrix
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r

def compactUniversalCayleyMatrix : Matrix Idx Idx A :=
  scalarSymplecticCayley (compactComplexDefiningMatrix r)

def compactUniversalCayleyInverse : Matrix Idx Idx A :=
  scalarSymplecticCayley (compactComplexDefiningMatrix r).transpose

theorem compactUniversalCayley_mul_inverse :
    compactUniversalCayleyMatrix r * compactUniversalCayleyInverse r = 1 := by
  have hT : compactComplexDefiningMatrix r * (compactComplexDefiningMatrix r).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp
      ((Matrix.mem_orthogonalGroup_iff' _ _).mpr
        (compactComplexDefiningMatrix_orthogonal r))
  change scalarSymplecticCayley (compactComplexDefiningMatrix r) *
    scalarSymplecticCayley (compactComplexDefiningMatrix r).transpose = 1
  rw [← map_mul, hT, map_one]

theorem compactUniversalCayley_inverse_mul :
    compactUniversalCayleyInverse r * compactUniversalCayleyMatrix r = 1 := by
  change scalarSymplecticCayley (compactComplexDefiningMatrix r).transpose *
    scalarSymplecticCayley (compactComplexDefiningMatrix r) = 1
  rw [← map_mul, compactComplexDefiningMatrix_orthogonal, map_one]

theorem compactUniversalCayley_offDiagonal :
    (compactUniversalCayleyMatrix r).toBlocks₁₂ = 0 ∧
      (compactUniversalCayleyMatrix r).toBlocks₂₁ = 0 :=
  scalarSymplecticCayley_offDiagonal _
    (scalarSymplectic_compact_commutes_J _
      (compactComplexDefiningMatrix_symplectic r)
      (compactComplexDefiningMatrix_orthogonal r))

theorem compactUniversalCayley_symplectic :
    compactUniversalCayleyMatrix r ∈ Matrix.symplecticGroup (Fin r) A :=
  scalarSymplecticCayley_symplectic _
    (SymplecticGroup.mem_iff'.mpr (compactComplexDefiningMatrix_symplectic r))

private theorem universalUpperBlock_mul_left (X Y : Matrix Idx Idx A)
    (hX : X.toBlocks₁₂ = 0) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, hX, Matrix.zero_mul, add_zero]

private theorem universalUpperBlock_mul_right (X Y : Matrix Idx Idx A)
    (hY : Y.toBlocks₂₁ = 0) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₂₁, hY, Matrix.mul_zero, add_zero]

private theorem universalUpperBlock_one :
    (1 : Matrix Idx Idx A).toBlocks₁₁ = 1 := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

/-- The upper-left block has an explicit inverse over the coordinate algebra. -/
def compactUniversalGeneralLinear : Matrix.GeneralLinearGroup (Fin r) A where
  val := (compactUniversalCayleyMatrix r).toBlocks₁₁
  inv := (compactUniversalCayleyInverse r).toBlocks₁₁
  val_inv := by
    have h := congrArg (fun X : Matrix Idx Idx A ↦ X.toBlocks₁₁)
      (compactUniversalCayley_mul_inverse r)
    rw [universalUpperBlock_mul_left r _ _ (compactUniversalCayley_offDiagonal r).1,
      universalUpperBlock_one] at h
    exact h
  inv_val := by
    have h := congrArg (fun X : Matrix Idx Idx A ↦ X.toBlocks₁₁)
      (compactUniversalCayley_inverse_mul r)
    rw [universalUpperBlock_mul_right r _ _ (compactUniversalCayley_offDiagonal r).2,
      universalUpperBlock_one] at h
    exact h

theorem compactUniversalCayley_eq_blocks :
    compactUniversalCayleyMatrix r = Matrix.fromBlocks
      (compactUniversalGeneralLinear r).val 0 0
      ((compactUniversalGeneralLinear r)⁻¹).val.transpose := by
  let X := compactUniversalCayleyMatrix r
  let U := compactUniversalGeneralLinear r
  obtain ⟨hB, hC⟩ := compactUniversalCayley_offDiagonal r
  have hm : Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ ∈
      Matrix.symplecticGroup (Fin r) A := by
    have h := compactUniversalCayley_symplectic r
    change X ∈ Matrix.symplecticGroup (Fin r) A at h
    rw [← Matrix.fromBlocks_toBlocks X, hB, hC] at h
    exact h
  have hd : U.val.transpose * X.toBlocks₂₂ = 1 := by
    change X.toBlocks₁₁.transpose * X.toBlocks₂₂ = 1
    have h := (SymplecticGroup.fromBlocks_mem_iff.mp hm).2.2
    simpa only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero] using h
  have hD : X.toBlocks₂₂ = (U⁻¹).val.transpose := by
    calc
      _ = (U⁻¹).val.transpose * (U.val.transpose * X.toBlocks₂₂) := by
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, U.mul_inv,
          Matrix.transpose_one, Matrix.one_mul]
      _ = _ := by rw [hd, Matrix.mul_one]
  change X = Matrix.fromBlocks U.val 0 0 (U⁻¹).val.transpose
  rw [← Matrix.fromBlocks_toBlocks X, hB, hC, hD]
  rfl

/-- The coordinate homomorphism supplied by the universal general-linear block. -/
def compactGeneralLinearCoordinateHom :
    TauCeti.GeneralLinear.coordinateHopfAlgebra ℂ r →ₐ[ℂ] A :=
  (TauCeti.GeneralLinear.generalLinearToPoint (R := ℂ) r
    (compactUniversalGeneralLinear r)).ofConv

theorem compactGeneralLinearCoordinateHom_matrix :
    (TauCeti.GeneralLinear.genericMatrix ℂ r).map (compactGeneralLinearCoordinateHom r) =
      (compactUniversalGeneralLinear r).val := by
  ext i j
  simp only [Matrix.map_apply, TauCeti.GeneralLinear.genericMatrix_apply,
    compactGeneralLinearCoordinateHom, TauCeti.GeneralLinear.generalLinearToPoint_apply]

end ClassicalFPP.SectionFour
