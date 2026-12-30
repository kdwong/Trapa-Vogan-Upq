import ClassicalFPP.SectionFourRationalTangentComplexification

/-! The original rational defining differential satisfies the compact
symplectic tangent equations, derived from the original preserved forms. -/

noncomputable section
open Matrix TauCeti.Comodule Module
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
local notation "A" => ℂ ⊗[ℝ] A₀

private theorem tangent_matrix_mul
    {I J K : Type*} [Fintype J] (Z : AlgebraicGroupLieAlgebra ℂ A)
    (X : Matrix I J A) (Y : Matrix J K A) :
    (X * Y).map (tangentFunctional A Z) =
      X.map (tangentFunctional A Z) * Y.map (Coalgebra.counit (R := ℂ)) +
        X.map (Coalgebra.counit (R := ℂ)) * Y.map (tangentFunctional A Z) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum,
    tangentFunctional_mul, Matrix.add_apply, Finset.sum_add_distrib]

private theorem counit_matrix_mul
    {I J K : Type*} [Fintype J] (X : Matrix I J A) (Y : Matrix J K A) :
    (X * Y).map (Coalgebra.counit (R := ℂ)) =
      X.map (Coalgebra.counit (R := ℂ)) * Y.map (Coalgebra.counit (R := ℂ)) :=
  Matrix.map_mul (f := Bialgebra.counitAlgHom ℂ A)

private theorem counit_matrix_J {I : Type*} [DecidableEq I] :
    (Matrix.J I A).map (Coalgebra.counit (R := ℂ)) = Matrix.J I ℂ :=
  Matrix.map_J I (Bialgebra.counitAlgHom ℂ A)

private theorem tangent_matrix_one
    {I : Type*} [DecidableEq I] (Z : AlgebraicGroupLieAlgebra ℂ A) :
    (1 : Matrix I I A).map (tangentFunctional A Z) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, tangentFunctional]

private theorem tangent_matrix_J
    {I : Type*} [DecidableEq I] (Z : AlgebraicGroupLieAlgebra ℂ A) :
    (Matrix.J I A).map (tangentFunctional A Z) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases h : i = j <;>
      simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, h, tangentFunctional]

theorem rationalDefiningCoefficientMatrix_counit
    {I : Type*} [Fintype I] [DecidableEq I]
    (E : RationalRepresentation A₀ (I → ℂ)) :
    (rationalDefiningCoefficientMatrix E).map (Coalgebra.counit (R := ℂ)) = 1 := by
  letI := E
  ext i j
  change Coalgebra.counit (R := ℂ) (coefficientMatrix (C := A) (Pi.basisFun ℂ I) i j) = _
  simpa only [Matrix.one_apply] using counit_coefficientMatrix (Pi.basisFun ℂ I) i j

/-- Differentiating the original orthogonal equation gives the original
skew-transpose tangent equation. -/
theorem rationalDefiningDifferentialMatrix_orthogonal
    {I : Type*} [Fintype I] [DecidableEq I]
    (E : RationalRepresentation A₀ (I → ℂ))
    (hO : (rationalDefiningCoefficientMatrix E).transpose *
      rationalDefiningCoefficientMatrix E = 1)
    (Z : AlgebraicGroupLieAlgebra ℂ A) :
    (rationalDefiningDifferentialMatrix E Z).transpose +
      rationalDefiningDifferentialMatrix E Z = 0 := by
  have h := congrArg (fun X : Matrix I I A ↦ X.map (tangentFunctional A Z)) hO
  rw [tangent_matrix_mul, tangent_matrix_one, Matrix.transpose_map,
    Matrix.transpose_map, rationalDefiningCoefficientMatrix_counit,
    Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at h
  exact h

/-- Differentiating the original symplectic form gives the actual
symplectic tangent equation. -/
theorem rationalDefiningDifferentialMatrix_symplectic
    {I : Type*} [Fintype I] [DecidableEq I]
    (E : RationalRepresentation A₀ ((I ⊕ I) → ℂ))
    (hJ : (rationalDefiningCoefficientMatrix E).transpose * Matrix.J I A *
      rationalDefiningCoefficientMatrix E = Matrix.J I A)
    (Z : AlgebraicGroupLieAlgebra ℂ A) :
    (rationalDefiningDifferentialMatrix E Z).transpose * Matrix.J I ℂ +
      Matrix.J I ℂ * rationalDefiningDifferentialMatrix E Z = 0 := by
  have h := congrArg (fun X : Matrix (I ⊕ I) (I ⊕ I) A ↦
    X.map (tangentFunctional A Z)) hJ
  simp only [tangent_matrix_mul, counit_matrix_mul, Matrix.transpose_map,
    counit_matrix_J, tangent_matrix_J, rationalDefiningCoefficientMatrix_counit,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h
  exact h

/-- The original defining differential is fixed by negative transpose,
as required by the original compact Cartan summand. -/
theorem rationalDefiningDifferentialMatrix_compact
    {I : Type*} [Fintype I] [DecidableEq I]
    (E : RationalRepresentation A₀ (I → ℂ))
    (hO : (rationalDefiningCoefficientMatrix E).transpose *
      rationalDefiningCoefficientMatrix E = 1)
    (Z : AlgebraicGroupLieAlgebra ℂ A) :
    -(rationalDefiningDifferentialMatrix E Z).transpose =
      rationalDefiningDifferentialMatrix E Z := by
  have h := rationalDefiningDifferentialMatrix_orthogonal E hO Z
  have he := congrArg Neg.neg (eq_neg_of_add_eq_zero_left h)
  simpa only [neg_neg] using he

end ClassicalFPP.SectionFour
