import Upq.CartanKernel
import Upq.CartanCorrection

/-! # The graph of the inverse element and conjugation of coefficients -/

noncomputable section
open ClassicalFPP Matrix
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}
variable (g : RealGroup p q)

theorem parts_inverse : parts g⁻¹ * parts g = 1 := by
  rw [parts,parts,submatrix_mul_equiv]
  have he : matrix g⁻¹ * matrix g = 1 := g.val.inv_val
  rw [he,submatrix_one_equiv]

theorem change_graph :
    incoming g⁻¹ * parts g = outgoing g ∧ outgoing g⁻¹ * parts g = incoming g := by
  have h := parts_inverse g
  unfold incoming outgoing
  conv at h => lhs; lhs; rw [← fromBlocks_toBlocks (parts g⁻¹)]
  conv at h => lhs; rhs; rw [← fromBlocks_toBlocks (parts g)]
  rw [fromBlocks_multiply,← fromBlocks_one,fromBlocks_inj] at h
  let A := (parts g).toBlocks₁₁
  let B := (parts g).toBlocks₁₂
  let C := (parts g).toBlocks₂₁
  let D := (parts g).toBlocks₂₂
  have he : parts g = fromBlocks A B C D := (fromBlocks_toBlocks _).symm
  rw [he,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_inj,fromBlocks_inj]
  exact ⟨⟨by simp,by simp,h.2.2⟩,⟨h.1,h.2.1,by simp⟩⟩

theorem graph_coeff : graph g * incoming g = outgoing g := by
  rw [graph,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp (incoming_unit g)),Matrix.mul_one]

theorem graph_inverse : graph g⁻¹ = (graph g)ᴴ := by
  have he : graph g⁻¹ * outgoing g = incoming g := by
    rw [← (change_graph g).1,← Matrix.mul_assoc,graph_coeff,(change_graph g).2]
  have hh : graph g⁻¹ * graph g = 1 := by
    conv => lhs; rhs; rw [graph]
    rw [← Matrix.mul_assoc,he,Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (incoming_unit g))]
  exact left_inv_eq_right_inv hh (mem_unitaryGroup_iff.mp (graph_unitary g))

abbrev exchangeVectors (p q : ℕ) : Equiv.Perm (Both p q) := Equiv.sumComm _ _

theorem kernel_inverse (i j : Both p q) :
    kernel g⁻¹ (exchangeVectors p q i) (exchangeVectors p q j) = conj (kernel g i j) := by
  rcases i with (i|i) <;> rcases j with (j|j) <;> cases i <;> cases j <;>
    simp [kernel,exchangeVectors,joint,graph_inverse,exchange,Function.Involutive.toPerm,switch]

end Upq.Cartan
end
