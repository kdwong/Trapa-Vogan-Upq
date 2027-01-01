import Upq.CartanTangent

/-! # Logarithmic derivatives of the two determinants -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

variable (g : RealGroup p q)

theorem lower_graph : (graph g).toBlocks₂₁ =
    -((parts g).toBlocks₂₂⁻¹ * (parts g).toBlocks₂₁) := by
  have h := graph_coeff g
  conv at h => lhs; lhs; rw [← fromBlocks_toBlocks (graph g)]
  simp only [incoming,outgoing,fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,zero_add,
    fromBlocks_inj] at h
  have hd : (graph g).toBlocks₂₂ = (parts g).toBlocks₂₂⁻¹ :=
    left_inv_eq_right_inv h.2.2.2 (Matrix.mul_nonsing_inv _ (lower_unit g))
  rw [← hd]
  exact eq_neg_of_add_eq_zero_left h.2.2.1

def traceLower (X : LieMatrix p q) :=
  X.toBlocks₂₂.trace - ((graph g).toBlocks₂₁ * X.toBlocks₁₂).trace

theorem trace_lower (X : LieMatrix p q) :
    ((parts g).toBlocks₂₂⁻¹ * (parts g * X).toBlocks₂₂).trace = traceLower g X := by
  have he : (parts g * X).toBlocks₂₂ =
      (parts g).toBlocks₂₁ * X.toBlocks₁₂ + (parts g).toBlocks₂₂ * X.toBlocks₂₂ := by
    conv_lhs => arg 1; rw [← fromBlocks_toBlocks (parts g),← fromBlocks_toBlocks X]
    rw [fromBlocks_multiply,toBlocks_fromBlocks₂₂]
  rw [he,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (lower_unit g),Matrix.one_mul,trace_add,traceLower,lower_graph,
    Matrix.neg_mul,trace_neg,sub_neg_eq_add,add_comm]

variable {γ : ℝ → RealGroup p q} {X : LieMatrix p q} {t : ℝ}

theorem Tangent.det (h : Tangent γ X t) :
    HasDerivAt (fun z ↦ (matrix (γ z)).det) ((matrix (γ t)).det * X.trace) t := by
  have hi : IsUnit (parts (γ t)) := by
    have he := parts_inverse (γ t)
    exact ⟨⟨_,_,mul_eq_one_comm.mp he,he⟩,rfl⟩
  have hd := det_derivative (A := fun z ↦ parts (γ z)) (B := parts (γ t) * X) h hi
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hi),
    Matrix.one_mul] at hd
  simpa only [parts,det_submatrix_equiv_self] using hd

theorem Tangent.lower (h : Tangent γ X t) :
    HasDerivAt (fun z ↦ lowerDet (γ z))
      (lowerDet (γ t) * traceLower (γ t) X) t := by
  rw [← trace_lower]
  exact det_derivative (A := fun z ↦ (parts (γ z)).toBlocks₂₂)
    (B := (parts (γ t) * X).toBlocks₂₂) (fun i j ↦ h (.inr i) (.inr j))
    ((isUnit_iff_isUnit_det _).mpr (lower_unit _))

end Upq.Cartan
end
