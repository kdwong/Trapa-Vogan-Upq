import ClassicalFPP.MatrixCentralizerHopfIdeal

/-! The defining ideal of a diagonal centralizer. -/
noncomputable section
open CategoryTheory TauCeti TauCeti.Comodule Matrix WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace RationalComodule
variable {B I : Type} [CommRing B] [HopfAlgebra ℂ B] [Fintype I] [DecidableEq I]

/-- The equations for a matrix to commute with a diagonal
endomorphism generate exactly the ideal of off-block entries. -/
theorem centralizer_diagonal_ideal (U : Matrix I I B) (w : I → ℂ) :
    matrixCentralizerIdeal U (diagonal w) =
      Ideal.span {x | ∃ i j, w i ≠ w j ∧ x = U i j} := by
  have md : (diagonal w).map (algebraMap ℂ B) =
      diagonal (fun i ↦ algebraMap ℂ B (w i)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply,h]
  have he (i j) : centralizerDefect U (diagonal w) i j = (w j - w i) • U i j := by
    rw [centralizerDefect,md,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Algebra.smul_def,map_sub]
    ring
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x ⟨⟨i,j⟩,rfl⟩
    change centralizerDefect U (diagonal w) i j ∈ Ideal.span {x | ∃ i j, w i ≠ w j ∧ x = U i j}
    rw [he]
    by_cases h : w i = w j
    · rw [h,sub_self,zero_smul]
      exact Ideal.zero_mem _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,j,h,rfl⟩)
  apply Ideal.span_le.mpr
  rintro x ⟨i,j,h,rfl⟩
  let J := matrixCentralizerIdeal U (diagonal w)
  have hx : centralizerDefect U (diagonal w) i j ∈ J :=
    Ideal.subset_span ⟨(i,j),rfl⟩
  rw [he] at hx
  have h' : (w j - w i)⁻¹ • ((w j - w i) • U i j) ∈ J := by
    rw [Algebra.smul_def]
    exact J.mul_mem_left _ hx
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr h.symm)] at h'

end RationalComodule

end ClassicalFPP
