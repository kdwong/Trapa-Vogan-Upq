import ClassicalFPP.SectionFourCompactAdjointDifferential
import Mathlib.LinearAlgebra.Matrix.DualNumber

/-! The dual-number matrix I + eta H preserves both compact forms
for every skew-transpose symplectic tangent matrix H. -/

noncomputable section
open Matrix LieAlgebra

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "Idx" => Fin r ⊕ Fin r
local notation "N" => Matrix Idx Idx ℂ
local notation "E" => (Matrix.dualNumberEquiv (R := ℂ) (n := Idx))

def compactInfinitesimalMatrix (H : N) : Matrix Idx Idx (DualNumber ℂ) :=
  (E).symm (1, H)

theorem compactInfinitesimalMatrix_equiv (H : N) :
    E (compactInfinitesimalMatrix r H) = (1, H) := (E).apply_symm_apply _

theorem compactInfinitesimalMatrix_fst (H : N) :
    (compactInfinitesimalMatrix r H).map TrivSqZeroExt.fst = 1 := rfl

theorem compactInfinitesimalMatrix_snd (H : N) :
    (compactInfinitesimalMatrix r H).map TrivSqZeroExt.snd = H := rfl

private theorem compactDualMatrix_transpose (X : Matrix Idx Idx (DualNumber ℂ)) :
    E X.transpose = ((E X).fst.transpose, (E X).snd.transpose) := rfl

private theorem compactDualMatrix_J :
    E (Matrix.J (Fin r) (DualNumber ℂ)) = (Matrix.J (Fin r) ℂ, 0) := by
  apply TrivSqZeroExt.ext
  · change (Matrix.J (Fin r) (DualNumber ℂ)).map TrivSqZeroExt.fst = Matrix.J (Fin r) ℂ
    exact Matrix.map_J (Fin r) (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
  · apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;>
      simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, hij]

theorem compactInfinitesimalMatrix_orthogonal (H : N) (hH : -H.transpose = H) :
    (compactInfinitesimalMatrix r H).transpose * compactInfinitesimalMatrix r H = 1 := by
  apply (E).injective
  rw [map_mul, compactDualMatrix_transpose, compactInfinitesimalMatrix_equiv,
    map_one]
  apply TrivSqZeroExt.ext
  · change (1 : N).transpose * 1 = 1
    simp
  · change (1 : N).transpose * H + H.transpose * 1 = 0
    rw [Matrix.transpose_one, one_mul, mul_one, neg_eq_iff_eq_neg.mp hH, add_neg_cancel]

theorem compactInfinitesimalMatrix_symplectic (H : LieAlgebra.Symplectic.sp (Fin r) ℂ) :
    compactInfinitesimalMatrix r H.val ∈ Matrix.symplecticGroup (Fin r) (DualNumber ℂ) := by
  have hH := H.property
  change H.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin r) ℂ) at hH
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hH
  change H.val.transpose * Matrix.J (Fin r) ℂ = Matrix.J (Fin r) ℂ * (-H.val) at hH
  apply SymplecticGroup.mem_iff'.mpr
  apply (E).injective
  rw [map_mul, map_mul, compactDualMatrix_transpose,
    compactInfinitesimalMatrix_equiv, compactDualMatrix_J]
  apply TrivSqZeroExt.ext
  · change ((1 : N).transpose * Matrix.J (Fin r) ℂ) * 1 = Matrix.J (Fin r) ℂ
    simp
  · change ((1 : N).transpose * Matrix.J (Fin r) ℂ) * H.val +
      ((1 : N).transpose * 0 + H.val.transpose * Matrix.J (Fin r) ℂ) * 1 = 0
    rw [Matrix.transpose_one, one_mul, mul_zero, zero_add, mul_one, hH, Matrix.mul_neg, add_neg_cancel]

end ClassicalFPP.SectionFour
