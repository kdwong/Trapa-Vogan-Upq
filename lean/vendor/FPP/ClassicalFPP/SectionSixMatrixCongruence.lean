import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Congruence of orthogonal forms and the induced Lie algebra isomorphism. -/

noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
  (D Q U : Matrix J J R) (hU : Invertible U) (hform : U.transpose * D * U = Q)

def orthogonalFormCongruence :
    skewAdjointMatricesLieSubalgebra D ≃ₗ⁅R⁆ skewAdjointMatricesLieSubalgebra Q :=
  (skewAdjointMatricesLieSubalgebraEquiv D U hU).trans
    (LieEquiv.ofEq _ _ (by rw [hform]))

theorem orthogonalFormCongruence_val (X : skewAdjointMatricesLieSubalgebra D) :
    (orthogonalFormCongruence D Q U hU hform X).val = U⁻¹ * X.val * U := by
  unfold orthogonalFormCongruence
  rw [LieEquiv.trans_apply, LieEquiv.ofEq_apply]
  exact skewAdjointMatricesLieSubalgebraEquiv_apply D U hU X

theorem orthogonalFormCongruence_val_of_inverse (V : Matrix J J R) (hinv : V * U = 1)
    (X : skewAdjointMatricesLieSubalgebra D) :
    (orthogonalFormCongruence D Q U hU hform X).val = V * X.val * U := by
  rw [orthogonalFormCongruence_val, Matrix.inv_eq_left_inv hinv]

end ClassicalFPP.SectionSix
