import ClassicalFPP.SectionFourSymplecticRadical
import Mathlib.Tactic.Ring

/-! The diagonal element of a symplectic Lie algebra and its adjoint action. -/

noncomputable section
open Matrix LieAlgebra
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

def nativeSignedDiagonal {I : Type*} (v : I → ℂ) : I ⊕ I → ℂ :=
  Sum.elim v (fun i ↦ -v i)

theorem symplecticLevi_diagonal_matrix {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℂ) :
    (symplecticLevi (Matrix.diagonal v)).val = Matrix.diagonal (nativeSignedDiagonal v) := by
  change Matrix.fromBlocks (Matrix.diagonal v) 0 0 (-(Matrix.diagonal v).transpose) = _
  rw [Matrix.diagonal_transpose, Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  rfl

theorem symplectic_diagonal_bracket {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℂ) (X : Matrix I I ℂ) (p q : I) :
    ⁅Matrix.diagonal v, X⁆ p q = (v p - v q) * X p q := by
  change (Matrix.diagonal v * X - X * Matrix.diagonal v) p q = _
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

end ClassicalFPP.SectionFour
