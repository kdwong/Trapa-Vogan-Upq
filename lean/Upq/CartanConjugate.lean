import Upq.CartanInverse

/-! # Conjugation of the normalized vacuum scalar -/

noncomputable section
open ClassicalFPP Matrix
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}
variable (g : RealGroup p q)

theorem det_inverse : (matrix g⁻¹).det = conj (matrix g).det := by
  have h : matrix g⁻¹ * matrix g = 1 := g.val.inv_val
  apply mul_right_cancel₀ (show (matrix g).det ≠ 0 from
    norm_ne_zero_iff.mp (by rw [det_norm]; norm_num))
  rw [← det_mul,h,det_one,Complex.conj_mul',det_norm]
  simp

theorem lower_inverse : lowerDet g⁻¹ = conj (lowerDet g) := by
  have h := congrArg (· * parts g⁻¹) (parts_unitary g)
  rw [Matrix.mul_assoc,mul_eq_one_comm.mp (parts_inverse g),Matrix.mul_one,parts_signature] at h
  have h' := congrArg Matrix.toBlocks₂₂ h
  conv at h' => lhs; arg 1; lhs; arg 1; rw [← fromBlocks_toBlocks (parts g)]
  conv at h' => rhs; arg 1; rhs; rw [← fromBlocks_toBlocks (parts g⁻¹)]
  simp only [fromBlocks_conjTranspose,fromBlocks_multiply,toBlocks_fromBlocks₂₂,
    Matrix.mul_zero,Matrix.mul_neg,Matrix.mul_one,zero_add,Matrix.zero_mul,Matrix.neg_mul,
    Matrix.one_mul,neg_inj] at h'
  rw [lowerDet,lowerDet,← h',det_conjTranspose]
  rfl

theorem correction_inverse {a b : ℤ} {r s : ℕ} (hd : (r:ℤ)-s = a-b) :
    correction g⁻¹ a b r = conj (correction g a b r) := by
  rw [correction_integral _ hd,correction_integral _ hd,det_inverse,lower_inverse,
    map_mul,map_mul,map_zpow₀,map_pow,map_pow,map_inv₀,map_inv₀]

end Upq.Cartan
end
