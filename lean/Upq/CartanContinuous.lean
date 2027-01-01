import Upq.CartanConjugate

/-! # Continuity of the unitary graph, the Gaussian kernel and the vacuum -/

noncomputable section
open ClassicalFPP Matrix
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}

theorem continuous_matrix_map : Continuous (matrix (p := p) (q := q)) :=
  Units.continuous_val.comp continuous_subtype_val

theorem continuous_parts : Continuous (parts (p := p) (q := q)) :=
  continuous_matrix_map.matrix_submatrix finSumFinEquiv finSumFinEquiv

theorem continuous_graph : Continuous (graph (p := p) (q := q)) := by
  have hi : Continuous (incoming (p := p) (q := q)) :=
    continuous_const.matrix_fromBlocks continuous_const
      (continuous_parts.matrix_submatrix Sum.inr Sum.inl)
      (continuous_parts.matrix_submatrix Sum.inr Sum.inr)
  have ho : Continuous (outgoing (p := p) (q := q)) :=
    (continuous_parts.matrix_submatrix Sum.inl Sum.inl).matrix_fromBlocks
      (continuous_parts.matrix_submatrix Sum.inl Sum.inr) continuous_const continuous_const
  refine ho.matrix_mul (continuous_iff_continuousAt.mpr fun g ↦ ?_)
  exact (continuousAt_matrix_inv (incoming g) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp (incoming_unit g)).ne_zero)).comp
      hi.continuousAt

theorem continuous_kernel : Continuous (kernel (p := p) (q := q)) := by
  have h : Continuous (joint (p := p) (q := q)) :=
    continuous_const.matrix_fromBlocks continuous_graph.matrix_conjTranspose.matrix_transpose
      continuous_graph.matrix_conjTranspose continuous_const
  exact h.matrix_submatrix exchange exchange

theorem continuous_lower : Continuous (lowerDet (p := p) (q := q)) :=
  (continuous_parts.matrix_submatrix Sum.inr Sum.inr).matrix_det

theorem continuous_correction {a b : ℤ} {r s : ℕ} (hd : (r:ℤ)-s = a-b) :
    Continuous (fun g : RealGroup p q ↦ correction g a b r) := by
  simp_rw [correction_integral _ hd]
  refine Continuous.mul (Continuous.mul (continuous_matrix_map.matrix_det.zpow₀ _ fun g ↦ ?_)
    ((continuous_lower.star.inv₀ fun g ↦ ?_).pow r))
    ((continuous_lower.inv₀ fun g ↦ (lower_unit g).ne_zero).pow s)
  · exact Or.inl (norm_ne_zero_iff.mp (by rw [det_norm]; norm_num))
  · exact (map_ne_zero (conj : ℂ →+* ℂ)).mpr (lower_unit g).ne_zero

end Upq.Cartan
end
