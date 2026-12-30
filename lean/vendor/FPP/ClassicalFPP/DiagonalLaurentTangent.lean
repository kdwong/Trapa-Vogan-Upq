import ClassicalFPP.DiagonalLaurentWeights
import ClassicalFPP.RationalTangent

/-! Coordinate tangents of the Laurent torus. -/

noncomputable section

open Langlands.LinearAlgebraicGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {I : Type*}

local notation "T" => DiagonalLaurentCoordinate I

@[simp] theorem diagonalLaurentExponent_single (i : I) (β : I → ℤ) (z : ℂ) :
    diagonalLaurentExponent i (AddMonoidAlgebra.single β z) = z * (β i : ℂ) := by
  have h : (AddMonoidAlgebra.single β z : T) = z • diagonalLaurentMonomial β := by
    simp [AddMonoidAlgebra.smul_single]
  rw [h, map_smul, diagonalLaurentExponent_monomial, smul_eq_mul]

private theorem diagonalLaurentExponent_mul (i : I) (x y : T) :
    diagonalLaurentExponent i (x * y) =
      Coalgebra.counit (R := ℂ) x * diagonalLaurentExponent i y +
        Coalgebra.counit (R := ℂ) y * diagonalLaurentExponent i x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz =>
    simp only [add_mul, map_add, hx, hz, mul_add]
    ring
  | single α a =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz =>
      simp only [mul_add, add_mul, map_add, hy, hz]
      ring
    | single β b =>
      simp only [AddMonoidAlgebra.single_mul_single, diagonalLaurentExponent_single,
        AddMonoidAlgebra.counit_single, Pi.add_apply, Int.cast_add]
      simp
      ring

local instance : Algebra T ℂ := counitAlgebra ℂ T

/-- The algebraic tangent at the identity whose value on each monomial
is its exponent in the indicated coordinate. -/
def diagonalLaurentTangent (i : I) : AlgebraicGroupLieAlgebra ℂ T :=
  identityDerivationEquivLeftInvariant ℂ T
    (Derivation.mk' (diagonalLaurentExponent i) (diagonalLaurentExponent_mul i))

theorem diagonalLaurentTangent_functional (i : I) :
    tangentFunctional T (diagonalLaurentTangent i) = diagonalLaurentExponent i := by
  exact congrArg (fun d : Derivation ℂ T ℂ ↦ d.toLinearMap)
    ((identityDerivationEquivLeftInvariant ℂ T).symm_apply_apply
      (Derivation.mk' (diagonalLaurentExponent i) (diagonalLaurentExponent_mul i)))

end ClassicalFPP
