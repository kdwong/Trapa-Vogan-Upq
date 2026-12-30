import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Analysis.Complex.Basic

/-! Real and imaginary parts of orthogonal matrices with a real defining form. -/

noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev realOrthogonalAlgebra (D : Matrix J J ℝ) := skewAdjointMatricesLieSubalgebra D
abbrev complexOrthogonalAlgebra (D : Matrix J J ℝ) :=
  skewAdjointMatricesLieSubalgebra (D.map (algebraMap ℝ ℂ))

def realMatrixInclusion : Matrix J J ℝ →ₗ⁅ℝ⁆ Matrix J J ℂ where
  toLinearMap := Complex.ofRealAm.toLinearMap.mapMatrix
  map_lie' {X Y} := by
    change (algebraMap ℝ ℂ).mapMatrix (X * Y - Y * X) =
      (algebraMap ℝ ℂ).mapMatrix X * (algebraMap ℝ ℂ).mapMatrix Y -
        (algebraMap ℝ ℂ).mapMatrix Y * (algebraMap ℝ ℂ).mapMatrix X
    rw [map_sub, map_mul, map_mul]

theorem realMatrixInclusion_apply (X : Matrix J J ℝ) :
    realMatrixInclusion X = X.map (algebraMap ℝ ℂ) := rfl

def realOrthogonalInclusion (D : Matrix J J ℝ) :
    realOrthogonalAlgebra D →ₗ⁅ℝ⁆ Matrix J J ℂ :=
  realMatrixInclusion.comp (realOrthogonalAlgebra D).incl

theorem realOrthogonalInclusion_mem (D : Matrix J J ℝ) (X : realOrthogonalAlgebra D) :
    realOrthogonalInclusion D X ∈ complexOrthogonalAlgebra D := by
  have hX := (mem_skewAdjointMatricesLieSubalgebra D X.val).mp X.property
  rw [mem_skewAdjointMatricesSubmodule] at hX
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (X.val.map (algebraMap ℝ ℂ)).transpose * D.map (algebraMap ℝ ℂ) =
    D.map (algebraMap ℝ ℂ) * -(X.val.map (algebraMap ℝ ℂ))
  have he := congrArg (algebraMap ℝ ℂ).mapMatrix hX
  simpa only [map_mul, map_neg] using! he

theorem matrixPart_mul_real (p : ℂ →ₗ[ℝ] ℝ) (X : Matrix J J ℂ) (D : Matrix J J ℝ) :
    (X * D.map (algebraMap ℝ ℂ)).map p = X.map p * D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change p (X i k * (D k j : ℂ)) = p (X i k) * D k j
  have he : X i k * (D k j : ℂ) = D k j • X i k := by
    simp only [Algebra.smul_def]
    exact mul_comm _ _
  rw [he, p.map_smul, smul_eq_mul, mul_comm]

theorem real_mul_matrixPart (p : ℂ →ₗ[ℝ] ℝ) (D : Matrix J J ℝ) (X : Matrix J J ℂ) :
    (D.map (algebraMap ℝ ℂ) * X).map p = D * X.map p := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change p ((D i k : ℂ) * X k j) = D i k * p (X k j)
  exact p.map_smul (D i k) (X k j)

theorem matrixPart_mem_orthogonal (D : Matrix J J ℝ) (p : ℂ →ₗ[ℝ] ℝ)
    (X : complexOrthogonalAlgebra D) : X.val.map p ∈ realOrthogonalAlgebra D := by
  have hX := (mem_skewAdjointMatricesLieSubalgebra _ X.val).mp X.property
  rw [mem_skewAdjointMatricesSubmodule] at hX
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (X.val.map p).transpose * D = D * -(X.val.map p)
  have he := congrArg (fun M : Matrix J J ℂ ↦ M.map p) hX
  rw [matrixPart_mul_real, real_mul_matrixPart] at he
  simpa only [Matrix.map_neg p p.map_neg] using! he

def orthogonalMatrixPart (D : Matrix J J ℝ) (p : ℂ →ₗ[ℝ] ℝ)
    (X : complexOrthogonalAlgebra D) : realOrthogonalAlgebra D :=
  ⟨X.val.map p, matrixPart_mem_orthogonal D p X⟩

theorem orthogonalMatrixPart_add (D : Matrix J J ℝ) (p : ℂ →ₗ[ℝ] ℝ)
    (X Y : complexOrthogonalAlgebra D) :
    orthogonalMatrixPart D p (X + Y) = orthogonalMatrixPart D p X + orthogonalMatrixPart D p Y := by
  apply Subtype.ext
  ext i j
  exact p.map_add (X.val i j) (Y.val i j)

theorem orthogonalMatrixPart_zero (D : Matrix J J ℝ) (p : ℂ →ₗ[ℝ] ℝ) :
    orthogonalMatrixPart D p 0 = 0 := by
  apply Subtype.ext
  ext i j
  exact p.map_zero

def orthogonalComplexScalar (D : Matrix J J ℝ) (c : ℂ) (X : realOrthogonalAlgebra D) :
    complexOrthogonalAlgebra D :=
  ⟨c • realOrthogonalInclusion D X,
    (complexOrthogonalAlgebra D).smul_mem c (realOrthogonalInclusion_mem D X)⟩

theorem orthogonalMatrixPart_scalar (D : Matrix J J ℝ) (p : ℂ →ₗ[ℝ] ℝ)
    (c : ℂ) (X : realOrthogonalAlgebra D) :
    orthogonalMatrixPart D p (orthogonalComplexScalar D c X) = (p c) • X := by
  apply Subtype.ext
  ext i j
  change p (c * (X.val i j : ℂ)) = (p c) * X.val i j
  calc
    p (c * (X.val i j : ℂ)) = p (X.val i j • c) := by
      congr 1
      simp only [Algebra.smul_def]
      exact mul_comm _ _
    _ = X.val i j * p c := p.map_smul _ _
    _ = p c * X.val i j := mul_comm _ _

theorem orthogonal_matrix_eq_real_add_imag (D : Matrix J J ℝ) (X : complexOrthogonalAlgebra D) :
    orthogonalComplexScalar D 1 (orthogonalMatrixPart D Complex.reLm X) +
      orthogonalComplexScalar D Complex.I (orthogonalMatrixPart D Complex.imLm X) = X := by
  apply Subtype.ext
  ext i j
  change (1 : ℂ) * (X.val i j).re + Complex.I * ((X.val i j).im : ℂ) = X.val i j
  rw [one_mul, mul_comm]
  exact Complex.re_add_im _

end ClassicalFPP.SectionSix
