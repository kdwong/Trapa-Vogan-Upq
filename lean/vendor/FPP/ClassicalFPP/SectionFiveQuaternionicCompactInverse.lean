import ClassicalFPP.SectionFiveQuaternionicCompactForm
import ClassicalFPP.SectionFiveQuaternionicCompactAlgebra

/-! Symplectic matrices give inverse points of the compact three-form group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix ClassicalFPP.SectionFour Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SectionFive

variable {I S : Type*} [Fintype I] [LinearOrder I] [CommRing S] [Algebra ℂ S]

theorem unitary_inverse_preserves_quaternionic_form (A : Matrix.GeneralLinearGroup I S)
    (F : Matrix I I S) (hF : A.val * F * A.val.transpose = F)
    (hFt : A.val.transpose * F * A.val = F) :
    scalarCompactInverseMatrix A * Matrix.fromBlocks F 0 0 (-F) *
      (scalarCompactInverseMatrix A).transpose = Matrix.fromBlocks F 0 0 (-F) := by
  have hl : A.val * F = F * (A⁻¹).val.transpose := by
    have h := congrArg (fun M ↦ M * (A⁻¹).val.transpose) hF
    simpa only [Matrix.mul_assoc, ← Matrix.transpose_mul, A.inv_mul,
      Matrix.transpose_one, Matrix.mul_one] using h
  have hr : (A⁻¹).val.transpose * F = F * A.val := by
    have h := congrArg (fun M ↦ (A⁻¹).val.transpose * M) hFt
    simpa only [← Matrix.mul_assoc, ← Matrix.transpose_mul, A.mul_inv,
      Matrix.transpose_one, Matrix.one_mul] using h.symm
  let X := scalarCompactInverseMatrix A
  have hc : X * Matrix.fromBlocks F 0 0 (-F) = Matrix.fromBlocks F 0 0 (-F) * X := by
    apply (scalarSymplecticCayley (I := I) (S := S)).injective
    rw [map_mul, map_mul, scalarCompactInverseMatrix_cayley,
      scalarSymplecticCayley_quaternionic_form]
    simp only [scalarSymplecticLeviMatrix, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
      Matrix.smul_mul, hl, hr, smul_zero]
  have hO : X * X.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp
      ((Matrix.mem_orthogonalGroup_iff' _ _).mpr (scalarCompactInverseMatrix_orthogonal A))
  change X * Matrix.fromBlocks F 0 0 (-F) * X.transpose = _
  rw [hc, Matrix.mul_assoc, hO, Matrix.mul_one]

theorem symplectic_inverse_compact_extra (r : ℕ) [Algebra ℝ S]
    (A : Matrix.GeneralLinearGroup (Fin (r + r)) S)
    (hA : toSymplecticBlocks r S A.val ∈ Matrix.symplecticGroup (Fin r) S) :
    scalarCompactInverseMatrix A *
      toSymplecticBlocks (r + r) S ((quaternionicCompactExtraForm r).map (algebraMap ℝ S)) *
      (scalarCompactInverseMatrix A).transpose =
        toSymplecticBlocks (r + r) S ((quaternionicCompactExtraForm r).map (algebraMap ℝ S)) := by
  rw [quaternionicCompactExtraForm_blocks]
  apply unitary_inverse_preserves_quaternionic_form A
  · exact (toSymplecticBlocks_mem_iff ℝ r _).mp hA
  · let E := toSymplecticBlocks r S
    have hJ : E ((symplecticFormMatrix ℝ r).map (algebraMap ℝ S)) = Matrix.J (Fin r) S := by
      rw [← toSymplecticBlocks_map]
      have he : toSymplecticBlocks r ℝ (symplecticFormMatrix ℝ r) = Matrix.J (Fin r) ℝ :=
        (Matrix.reindex finSumFinEquiv finSumFinEquiv).symm_apply_apply _
      rw [he, Matrix.map_J]
    have ht : E A.val.transpose = (E A.val).transpose := (Matrix.transpose_reindex _ _ _).symm
    apply E.injective
    rw [map_mul, map_mul, ht, hJ]
    exact SymplecticGroup.mem_iff'.mp hA

end ClassicalFPP.SectionFive
