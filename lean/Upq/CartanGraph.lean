import Upq.CartanLift

/-! # The unitary matrix of the graph in positive and negative coordinates -/

noncomputable section
open ClassicalFPP Matrix
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}
open scoped ComplexOrder
variable (g : RealGroup p q)

def incoming := fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0
  (parts g).toBlocks₂₁ (parts g).toBlocks₂₂

def outgoing := fromBlocks (parts g).toBlocks₁₁ (parts g).toBlocks₁₂
  0 (1 : Matrix (Fin q) (Fin q) ℂ)

theorem gram : (outgoing g)ᴴ * outgoing g = (incoming g)ᴴ * incoming g := by
  let A := (parts g).toBlocks₁₁
  let B := (parts g).toBlocks₁₂
  let C := (parts g).toBlocks₂₁
  let D := (parts g).toBlocks₂₂
  have he : parts g = fromBlocks A B C D := (fromBlocks_toBlocks _).symm
  have h := parts_unitary g
  rw [he,parts_signature,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_multiply,
    fromBlocks_inj] at h
  simp only [Matrix.mul_zero,Matrix.mul_neg,Matrix.mul_one,add_zero,zero_add,Matrix.neg_mul] at h
  simp only [← sub_eq_add_neg,sub_eq_iff_eq_add,zero_add] at h
  obtain ⟨ha,hb,hc,hd⟩ := h
  change (fromBlocks A B 0 1)ᴴ * fromBlocks A B 0 1 =
    (fromBlocks 1 0 C D)ᴴ * fromBlocks 1 0 C D
  simp only [fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_inj,
    conjTranspose_zero,conjTranspose_one,Matrix.mul_zero,
    Matrix.mul_one,add_zero,zero_add,ha,hb,hc,hd,true_and]
  abel

theorem incoming_unit : IsUnit (incoming g) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w he
  have h₁ : incoming g *ᵥ (v-w) = 0 := by rw [mulVec_sub,he,sub_self]
  have h₂ : outgoing g *ᵥ (v-w) = 0 := by
    rw [← conjTranspose_mul_self_mulVec_eq_zero,gram,conjTranspose_mul_self_mulVec_eq_zero,h₁]
  simp only [incoming,outgoing,fromBlocks_mulVec,one_mulVec,zero_mulVec,add_zero,zero_add] at h₁ h₂
  funext i
  cases i with
  | inl i => exact sub_eq_zero.mp (congrFun h₁ (.inl i))
  | inr i => exact sub_eq_zero.mp (congrFun h₂ (.inr i))

theorem lower_unit : IsUnit (lowerDet g) := by
  have h := (isUnit_iff_isUnit_det _).mp (incoming_unit g)
  rw [incoming,det_fromBlocks_zero₁₂,det_one,one_mul] at h
  exact h

def graph := outgoing g * (incoming g)⁻¹

theorem graph_unitary : graph g ∈ Matrix.unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff,mul_eq_one_comm,star_eq_conjTranspose,graph,conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (outgoing g)ᴴ,gram,Matrix.mul_assoc (incoming g)ᴴ,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (incoming_unit g)),Matrix.mul_one,
    ← conjTranspose_mul,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (incoming_unit g)),
    conjTranspose_one]

theorem graph_one : graph (1 : RealGroup p q) = 1 := by
  have he : parts (1 : RealGroup p q) = 1 := by
    change ((1 : UnitaryMatrixLie p q).submatrix finSumFinEquiv finSumFinEquiv) = 1
    exact submatrix_one_equiv _
  have h₁ : incoming (1 : RealGroup p q) = 1 := by
    rw [incoming,he]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply,toBlocks₂₁,toBlocks₂₂]
  have h₂ : outgoing (1 : RealGroup p q) = 1 := by
    rw [outgoing,he]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply,toBlocks₁₁,toBlocks₁₂]
  simp [graph,h₁,h₂]

end Upq.Cartan
end
