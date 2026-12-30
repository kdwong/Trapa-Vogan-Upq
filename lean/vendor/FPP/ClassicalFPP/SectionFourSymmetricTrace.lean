import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.PID
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic

/-! The actual symmetric-matrix action and the common infinitesimal
determinant character in the folded comparison of Lemma 4.2. -/

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I ℂ

def symmetricMatrices (I : Type*) [Fintype I] [DecidableEq I] : Submodule ℂ (Matrix I I ℂ) where
  carrier := {B | B.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := fun hB hC ↦ hB.add hC
  smul_mem' := fun c _ hB ↦ hB.smul c

def symmetricMatrixAmbientAction (A : M) : Module.End ℂ M where
  toFun B := A * B + B * A.transpose
  map_add' B C := by simp [mul_add, add_mul]; abel
  map_smul' c B := by simp [smul_add]

theorem symmetricMatrixAction_preserves (A : M) (B : symmetricMatrices I) :
    symmetricMatrixAmbientAction A B.val ∈ symmetricMatrices I := by
  change (A * B.val + B.val * A.transpose).transpose = A * B.val + B.val * A.transpose
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, B.property.eq]
  abel

def symmetricMatrixAction (A : M) : Module.End ℂ (symmetricMatrices I) :=
  (symmetricMatrixAmbientAction A).restrict (fun B hB ↦ symmetricMatrixAction_preserves A ⟨B, hB⟩)

@[simp] theorem symmetricMatrixAction_val (A : M) (B : symmetricMatrices I) :
    (symmetricMatrixAction A B).val = A * B.val + B.val * A.transpose := rfl

def symmetricMatrixLieHom : M →ₗ⁅ℂ⁆ Module.End ℂ (symmetricMatrices I) where
  toFun := symmetricMatrixAction
  map_add' A C := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    change (A + C) * B.val + B.val * (A + C).transpose = _
    simp [Matrix.transpose_add, add_mul, mul_add]
    abel
  map_smul' c A := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    change (c • A) * B.val + B.val * (c • A).transpose = c • (A * B.val + B.val * A.transpose)
    simp [Matrix.transpose_smul, smul_add]
  map_lie' {A C} := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    change (A * C - C * A) * B.val + B.val * (A * C - C * A).transpose =
      A * (C * B.val + B.val * C.transpose) + (C * B.val + B.val * C.transpose) * A.transpose -
        (C * (A * B.val + B.val * A.transpose) + (A * B.val + B.val * A.transpose) * C.transpose)
    simp only [Matrix.transpose_sub, Matrix.transpose_mul]
    noncomm_ring

def matrixTranspose : Module.End ℂ M := (Matrix.transposeLinearEquiv I I ℂ ℂ).toLinearMap

def matrixSymmetrizer : Module.End ℂ M := (1 / 2 : ℂ) • (LinearMap.id + matrixTranspose)

theorem matrixSymmetrizer_mem (B : M) : matrixSymmetrizer B ∈ symmetricMatrices I := by
  change (((1 / 2 : ℂ) • (B + B.transpose)).transpose) = (1 / 2 : ℂ) • (B + B.transpose)
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem matrixSymmetrizer_of_symmetric (B : symmetricMatrices I) : matrixSymmetrizer B.val = B.val := by
  change (1 / 2 : ℂ) • (B.val + B.val.transpose) = B.val
  rw [B.property.eq]
  module

private theorem matrixBasis_repr (B : M) (i j : I) :
    (Matrix.stdBasis ℂ I I).repr B (i, j) = B i j := by
  simp [Matrix.stdBasis]

theorem matrixEnd_trace (F : Module.End ℂ M) :
    LinearMap.trace ℂ M F = ∑ i, ∑ j, F (Matrix.single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ I I)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rw [Fintype.sum_prod_type]
  simp only [matrixBasis_repr, Matrix.stdBasis_eq_single]

theorem symmetricMatrixAmbientAction_trace (A : M) :
    LinearMap.trace ℂ M (symmetricMatrixAmbientAction A) =
      2 * (Fintype.card I : ℂ) * Matrix.trace A := by
  have hd (i j : I) : symmetricMatrixAmbientAction A (Matrix.single i j 1) i j = A i i + A j j := by
    simp [symmetricMatrixAmbientAction, Matrix.mul_apply, Matrix.single, Matrix.transpose_apply]
  rw [matrixEnd_trace]
  simp_rw [hd, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag]
  ring

theorem symmetricMatrixAmbientAction_transpose_trace (A : M) :
    LinearMap.trace ℂ M ((symmetricMatrixAmbientAction A).comp matrixTranspose) =
      2 * Matrix.trace A := by
  have hd (i j : I) : ((symmetricMatrixAmbientAction A).comp matrixTranspose)
      (Matrix.single i j 1) i j = if i = j then 2 * A i i else 0 := by
    by_cases h : i = j
    · subst j
      simp [symmetricMatrixAmbientAction, matrixTranspose, Matrix.mul_apply, Matrix.single,
        Matrix.transpose_apply, two_mul]
    · simp [symmetricMatrixAmbientAction, matrixTranspose, Matrix.mul_apply, Matrix.single,
        Matrix.transpose_apply, h, Ne.symm h]
  rw [matrixEnd_trace]
  simp_rw [hd]
  simp [Matrix.trace, Matrix.diag, Finset.mul_sum]

theorem symmetricMatrixAction_trace (A : M) :
    LinearMap.trace ℂ (symmetricMatrices I) (symmetricMatrixAction A) =
      ((Fintype.card I : ℂ) + 1) * Matrix.trace A := by
  let G := (symmetricMatrixAmbientAction A).comp matrixSymmetrizer
  have hG (B : M) : G B ∈ symmetricMatrices I :=
    symmetricMatrixAction_preserves A ⟨matrixSymmetrizer B, matrixSymmetrizer_mem B⟩
  have hr : G.restrict (fun B _ ↦ hG B) = symmetricMatrixAction A := by
    apply LinearMap.ext
    intro B
    apply Subtype.ext
    change symmetricMatrixAmbientAction A (matrixSymmetrizer B.val) = symmetricMatrixAmbientAction A B.val
    rw [matrixSymmetrizer_of_symmetric]
  have ht := LinearMap.trace_restrict_eq_of_forall_mem (symmetricMatrices I) G hG
  rw [hr] at ht
  rw [ht]
  have he : G = (1 / 2 : ℂ) • symmetricMatrixAmbientAction A +
      (1 / 2 : ℂ) • (symmetricMatrixAmbientAction A).comp matrixTranspose := by
    apply LinearMap.ext
    intro B
    simp only [G, matrixSymmetrizer, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add]
    module
  rw [he, map_add, map_smul, map_smul, symmetricMatrixAmbientAction_trace,
    symmetricMatrixAmbientAction_transpose_trace]
  simp only [smul_eq_mul]
  ring

theorem folded_common_character_trace {d e : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ) :
    (e : ℂ) * Matrix.trace A + (d : ℂ) * Matrix.trace B +
        LinearMap.trace ℂ (symmetricMatrices (Fin d)) (symmetricMatrixAction A) +
        LinearMap.trace ℂ (symmetricMatrices (Fin e)) (symmetricMatrixAction B) =
      ((d : ℂ) + e + 1) * (Matrix.trace A + Matrix.trace B) := by
  rw [symmetricMatrixAction_trace, symmetricMatrixAction_trace]
  simp only [Fintype.card_fin]
  ring

end ClassicalFPP.SectionFour
