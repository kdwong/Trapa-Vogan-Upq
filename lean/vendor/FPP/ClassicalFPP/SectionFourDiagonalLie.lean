import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! Commutativity of the diagonal matrix Lie algebra. -/

noncomputable section
open Matrix

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

theorem matrix_lie_eq_zero_of_isDiag {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {X Y : Matrix I I R} (hX : X.IsDiag) (hY : Y.IsDiag) : ⁅X, Y⁆ = 0 := by
  change X * Y - Y * X = 0
  rw [← Matrix.IsDiag.diagonal_diag hX, ← Matrix.IsDiag.diagonal_diag hY,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  apply sub_eq_zero.mpr
  congr 1
  funext i
  exact mul_comm _ _

end ClassicalFPP.SectionFour
