import Upq.VacuumDeterminant

/-! # The two diagonal blocks of a pseudo-unitary matrix in the determinant character -/

noncomputable section
open ClassicalFPP Matrix
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}
local notation "J" => unitarySignatureMatrix p q
local notation "e" => (finSumFinEquiv : Index p q ≃ _)

abbrev parts (g : RealGroup p q) := (matrix g).submatrix e e

def upperDet (g : RealGroup p q) := (parts g).toBlocks₁₁.det
def lowerDet (g : RealGroup p q) := (parts g).toBlocks₂₂.det

theorem blocks_det (g : RealGroup p q) : modulus g = ‖upperDet g‖ * ‖lowerDet g‖ := by
  have h : (blocks (matrix g)).submatrix e e =
      fromBlocks (parts g).toBlocks₁₁ 0 0 (parts g).toBlocks₂₂ := by
    ext i j
    rw [submatrix_apply,blocks,UnitaryMatrixCoordinates.BlockInductionCoordinates.signature_diagonal,
      Matrix.smul_apply,Matrix.add_apply,mul_diagonal,diagonal_mul]
    cases i <;> cases j <;>
      simp [UnitarySection.row,parts,smul_eq_mul,toBlocks₁₁,toBlocks₂₂] <;> ring
  unfold modulus
  rw [← det_submatrix_equiv_self e,h,det_fromBlocks_zero₂₁,norm_mul]
  rfl

theorem parts_signature :
    (J).submatrix e e =
      fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ) := by
  rw [UnitaryMatrixCoordinates.BlockInductionCoordinates.signature_diagonal]
  ext i j
  simp only [submatrix_apply,diagonal_apply,Equiv.apply_eq_iff_eq]
  cases i <;> cases j <;> simp [Matrix.one_apply,UnitarySection.row]
  split_ifs <;> simp

theorem parts_unitary (g : RealGroup p q) :
    (parts g)ᴴ * (J).submatrix e e * parts g = (J).submatrix e e := by
  simp only [parts,conjTranspose_submatrix,submatrix_mul_equiv]
  exact congrArg (fun X : UnitaryMatrixLie p q ↦ X.submatrix e e) g.property

theorem det_norm (g : RealGroup p q) : ‖(matrix g).det‖ = 1 := by
  have h := congrArg (fun M : Matrix (Index p q) (Index p q) ℂ ↦ ‖M.det‖) (parts_unitary g)
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,parts,det_submatrix_equiv_self,
    parts_signature,det_fromBlocks_zero₂₁,det_neg,det_one,norm_one,norm_pow,norm_neg,
    one_pow,one_mul,mul_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sq,one_pow,h])

theorem upper_lower (g : RealGroup p q) :
    upperDet g = conj (lowerDet g) * (matrix g).det := by
  let A := (parts g).toBlocks₁₁
  let B := (parts g).toBlocks₁₂
  let C := (parts g).toBlocks₂₁
  let D := (parts g).toBlocks₂₂
  have he : parts g = fromBlocks A B C D := (fromBlocks_toBlocks _).symm
  have h := parts_unitary g
  rw [he,parts_signature,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_multiply,
    fromBlocks_inj] at h
  have hl := h.2.2.1
  have hr := h.2.2.2
  simp only [Matrix.mul_zero,Matrix.mul_neg,Matrix.mul_one,add_zero,zero_add,Matrix.neg_mul] at hl hr
  have hf : fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 (-Bᴴ) Dᴴ * parts g =
      fromBlocks A B 0 1 := by
    rw [he,fromBlocks_multiply,fromBlocks_inj]
    refine ⟨by simp,by simp,?_,?_⟩
    · rw [add_comm]
      simpa [Matrix.neg_mul] using congrArg Neg.neg hl
    · rw [add_comm]
      simpa [Matrix.neg_mul] using congrArg Neg.neg hr
  have hh := congrArg Matrix.det hf
  rw [det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,det_one,one_mul,
    mul_one,det_conjTranspose,parts,det_submatrix_equiv_self] at hh
  exact hh.symm

theorem upper_one : upperDet (1 : RealGroup p q) = 1 := by
  have h : parts (1 : RealGroup p q) = 1 := by
    change ((1 : UnitaryMatrixLie p q).submatrix e e) = 1
    exact submatrix_one_equiv _
  have ht : (1 : Matrix (Index p q) (Index p q) ℂ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁,Matrix.one_apply]
  rw [upperDet,h,ht,det_one]

end Upq.Cartan
end
