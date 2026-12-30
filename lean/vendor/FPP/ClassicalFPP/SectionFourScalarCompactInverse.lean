import ClassicalFPP.SectionFourScalarSymplecticCoordinates

/-! The inverse compact matrix construction over a complex algebra. -/

noncomputable section
open Matrix

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I S : Type*} [Fintype I] [LinearOrder I] [CommRing S] [Algebra ℂ S]
local notation "N" => Matrix (I ⊕ I) (I ⊕ I) S

def scalarSymplecticLeviMatrix (U : Matrix.GeneralLinearGroup I S) : N :=
  Matrix.fromBlocks U.val 0 0 (U⁻¹).val.transpose

theorem scalarSymplecticLeviMatrix_mem (U : Matrix.GeneralLinearGroup I S) :
    scalarSymplecticLeviMatrix U ∈ Matrix.symplecticGroup I S := by
  rw [SymplecticGroup.mem_iff]
  simp only [scalarSymplecticLeviMatrix, Matrix.J, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_transpose,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, ← Matrix.transpose_mul,
    U.mul_inv, Matrix.transpose_one, neg_zero]

theorem scalarSymplecticLeviMatrix_commutes (U : Matrix.GeneralLinearGroup I S) :
    scalarSymplecticLeviMatrix U * scalarSymplecticBlockGrading I S =
      scalarSymplecticBlockGrading I S * scalarSymplecticLeviMatrix U := by
  simp [scalarSymplecticLeviMatrix, scalarSymplecticBlockGrading_eq,
    Matrix.fromBlocks_multiply]

def scalarCompactInverseMatrix (U : Matrix.GeneralLinearGroup I S) : N :=
  scalarSymplecticCayley.symm (scalarSymplecticLeviMatrix U)

theorem scalarCompactInverseMatrix_apply (U : Matrix.GeneralLinearGroup I S) :
    scalarCompactInverseMatrix U = scalarSymplecticCayleyMatrix I S *
      scalarSymplecticLeviMatrix U * scalarSymplecticCayleyInverse I S := rfl

theorem scalarCompactInverseMatrix_map
    {T : Type*} [CommRing T] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (U : Matrix.GeneralLinearGroup I S) :
    (scalarCompactInverseMatrix U).map f =
      scalarCompactInverseMatrix (Matrix.GeneralLinearGroup.map f.toRingHom U) := by
  have hL : (scalarSymplecticCayleyMatrix I S).map f =
      scalarSymplecticCayleyMatrix I T := by
    ext i j
    exact f.commutes (symplecticCayleyMatrix I i j)
  have hR : (scalarSymplecticCayleyInverse I S).map f =
      scalarSymplecticCayleyInverse I T := by
    ext i j
    exact f.commutes (symplecticCayleyInverse I i j)
  have hU : (U⁻¹).val.map f =
      ((Matrix.GeneralLinearGroup.map f.toRingHom U)⁻¹).val := by
    change (Matrix.GeneralLinearGroup.map f.toRingHom (U⁻¹)).val = _
    rw [Matrix.GeneralLinearGroup.map_inv]
  simp only [scalarCompactInverseMatrix_apply, Matrix.map_mul,
    scalarSymplecticLeviMatrix, Matrix.fromBlocks_map,
    Matrix.transpose_map, hL, hR, hU]
  simp

theorem scalarCompactInverseMatrix_cayley (U : Matrix.GeneralLinearGroup I S) :
    scalarSymplecticCayley (scalarCompactInverseMatrix U) = scalarSymplecticLeviMatrix U :=
  scalarSymplecticCayley.apply_symm_apply _

theorem scalarCompactInverseMatrix_symplectic (U : Matrix.GeneralLinearGroup I S) :
    scalarCompactInverseMatrix U ∈ Matrix.symplecticGroup I S := by
  let l : Matrix.symplecticGroup I S :=
    ⟨scalarSymplecticCayleyMatrix I S,
      SymplecticGroup.map_mem (symplecticCayleyElement (I := I)).property (algebraMap ℂ S)⟩
  have hli : (l⁻¹).val = scalarSymplecticCayleyInverse I S := by
    rw [SymplecticGroup.coe_inv']
    exact Matrix.inv_eq_left_inv scalarSymplecticCayley_inverse_mul
  have h := (l * (⟨scalarSymplecticLeviMatrix U,
    scalarSymplecticLeviMatrix_mem U⟩ : Matrix.symplecticGroup I S) * l⁻¹).property
  change scalarSymplecticCayleyMatrix I S * scalarSymplecticLeviMatrix U *
    (l⁻¹).val ∈ Matrix.symplecticGroup I S at h
  rw [hli] at h
  exact h

theorem scalarCompactInverseMatrix_commutes_J (U : Matrix.GeneralLinearGroup I S) :
    scalarCompactInverseMatrix U * Matrix.J I S =
      Matrix.J I S * scalarCompactInverseMatrix U := by
  apply (scalarSymplecticCayley (I := I) (S := S)).injective
  rw [map_mul, map_mul, scalarCompactInverseMatrix_cayley, scalarSymplecticCayley_J,
    Matrix.mul_smul, Matrix.smul_mul, scalarSymplecticLeviMatrix_commutes]

theorem scalarCompactInverseMatrix_orthogonal (U : Matrix.GeneralLinearGroup I S) :
    (scalarCompactInverseMatrix U).transpose * scalarCompactInverseMatrix U = 1 := by
  let X := scalarCompactInverseMatrix U
  have hcomm := scalarCompactInverseMatrix_commutes_J U
  have hform := SymplecticGroup.mem_iff'.mp (scalarCompactInverseMatrix_symplectic U)
  have hJ : Matrix.J I S * (-Matrix.J I S) = 1 := by
    rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
  rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc] at hform
  have h := congrArg (fun Y : N ↦ Y * (-Matrix.J I S)) hform
  rwa [Matrix.mul_assoc, hJ, Matrix.mul_one] at h

theorem scalarSymplecticCayley_map
    {T : Type*} [CommRing T] [Algebra ℂ T] (f : S →ₐ[ℂ] T) (X : N) :
    (scalarSymplecticCayley X).map f = scalarSymplecticCayley (X.map f) := by
  have hL : (scalarSymplecticCayleyMatrix I S).map f =
      scalarSymplecticCayleyMatrix I T := by
    ext i j
    exact f.commutes (symplecticCayleyMatrix I i j)
  have hR : (scalarSymplecticCayleyInverse I S).map f =
      scalarSymplecticCayleyInverse I T := by
    ext i j
    exact f.commutes (symplecticCayleyInverse I i j)
  rw [scalarSymplecticCayley_apply, Matrix.map_mul, Matrix.map_mul, hL, hR,
    scalarSymplecticCayley_apply]

end ClassicalFPP.SectionFour
