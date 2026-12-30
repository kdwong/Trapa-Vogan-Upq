import ClassicalFPP.SectionFourSymmetricTrace
import Mathlib.Algebra.Lie.Classical

/-! The symmetric matrices as an actual nilpotent subspace of the
symplectic Lie algebra, with their Levi action and trace character. -/

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I ℂ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp I ℂ

def symplecticLeviMatrix (A : M) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks A 0 0 (-A.transpose)

theorem symplecticLeviMatrix_mem (A : M) : symplecticLeviMatrix A ∈ 𝔰𝔭 := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change (symplecticLeviMatrix A).transpose * Matrix.J I ℂ =
    Matrix.J I ℂ * (-symplecticLeviMatrix A)
  simp [symplecticLeviMatrix, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

def symplecticLevi : M →ₗ⁅ℂ⁆ 𝔰𝔭 where
  toFun A := ⟨symplecticLeviMatrix A, symplecticLeviMatrix_mem A⟩
  map_add' A B := by
    apply Subtype.ext
    simp [symplecticLeviMatrix, Matrix.transpose_add, Matrix.fromBlocks_add]
    abel
  map_smul' c A := by
    apply Subtype.ext
    simp [symplecticLeviMatrix, Matrix.transpose_smul, Matrix.fromBlocks_smul]
  map_lie' {A B} := by
    apply Subtype.ext
    change symplecticLeviMatrix (A * B - B * A) =
      symplecticLeviMatrix A * symplecticLeviMatrix B - symplecticLeviMatrix B * symplecticLeviMatrix A
    simp only [symplecticLeviMatrix, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, zero_add, add_zero]
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks]

def symplecticUpper : symmetricMatrices I →ₗ[ℂ] 𝔰𝔭 where
  toFun B := ⟨Matrix.fromBlocks 0 B.val 0 0, by
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule]
    change (Matrix.fromBlocks (0 : M) B.val 0 0).transpose * Matrix.J I ℂ =
      Matrix.J I ℂ * (-Matrix.fromBlocks (0 : M) B.val 0 0)
    simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_neg, B.property.eq]⟩
  map_add' B C := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_add]
  map_smul' c B := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_smul]

theorem symplecticUpper_injective : Function.Injective (symplecticUpper (I := I)) := by
  intro B C h
  apply Subtype.ext
  ext i j
  exact congrArg (fun X : 𝔰𝔭 ↦ X.val (.inl i) (.inr j)) h

theorem symplecticUpper_lie (A : M) (B : symmetricMatrices I) :
    ⁅symplecticLevi A, symplecticUpper B⁆ = symplecticUpper (symmetricMatrixAction A B) := by
  apply Subtype.ext
  change symplecticLeviMatrix A * Matrix.fromBlocks 0 B.val 0 0 -
    Matrix.fromBlocks 0 B.val 0 0 * symplecticLeviMatrix A =
      Matrix.fromBlocks 0 (A * B.val + B.val * A.transpose) 0 0
  simp [symplecticLeviMatrix, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

theorem symplecticUpper_abelian (B C : symmetricMatrices I) :
    ⁅symplecticUpper B, symplecticUpper C⁆ = 0 := by
  apply Subtype.ext
  change Matrix.fromBlocks (0 : M) B.val 0 0 * Matrix.fromBlocks 0 C.val 0 0 -
    Matrix.fromBlocks 0 C.val 0 0 * Matrix.fromBlocks 0 B.val 0 0 = 0
  simp [Matrix.fromBlocks_multiply]

def symplecticUpperSpace (I : Type*) [Fintype I] [DecidableEq I] :
    Submodule ℂ (LieAlgebra.Symplectic.sp I ℂ) :=
  LinearMap.range (symplecticUpper (I := I))

theorem symplecticUpperSpace_stable (A : M) (X : 𝔰𝔭)
    (hX : X ∈ symplecticUpperSpace I) : ⁅symplecticLevi A, X⁆ ∈ symplecticUpperSpace I := by
  obtain ⟨B, rfl⟩ := hX
  exact ⟨symmetricMatrixAction A B, (symplecticUpper_lie A B).symm⟩

def symplecticUpperAdjoint (A : M) : Module.End ℂ (symplecticUpperSpace I) :=
  (LieAlgebra.ad ℂ 𝔰𝔭 (symplecticLevi A)).restrict (symplecticUpperSpace_stable A)

def symplecticUpperEquiv : symmetricMatrices I ≃ₗ[ℂ] symplecticUpperSpace I :=
  LinearEquiv.ofInjective symplecticUpper symplecticUpper_injective

theorem symplecticUpperEquiv_intertwines (A : M) (B : symmetricMatrices I) :
    symplecticUpperAdjoint A (symplecticUpperEquiv B) =
      symplecticUpperEquiv (symmetricMatrixAction A B) := by
  apply Subtype.ext
  exact symplecticUpper_lie A B

theorem symplecticUpperAdjoint_trace (A : M) :
    LinearMap.trace ℂ (symplecticUpperSpace I) (symplecticUpperAdjoint A) =
      ((Fintype.card I : ℂ) + 1) * Matrix.trace A := by
  have he : symplecticUpperAdjoint A =
      (symplecticUpperEquiv (I := I)).conj (symmetricMatrixAction A) := by
    apply LinearMap.ext
    intro X
    obtain ⟨B, rfl⟩ := symplecticUpperEquiv.surjective X
    simpa using symplecticUpperEquiv_intertwines A B
  rw [he, LinearMap.trace_conj', symmetricMatrixAction_trace]

def symmetricRoot (i j : I) : symmetricMatrices I :=
  ⟨Matrix.single i j 1 + Matrix.single j i 1, by
    change (Matrix.single i j (1 : ℂ) + Matrix.single j i 1).transpose = _
    simp [Matrix.transpose_add, Matrix.transpose_single, add_comm]⟩

theorem symmetricRoot_ne_zero (i j : I) : symmetricRoot i j ≠ 0 := by
  intro h
  have he := congrArg (fun B : symmetricMatrices I ↦ B.val i j) h
  by_cases hij : i = j
  · subst j
    norm_num [symmetricRoot, Matrix.single] at he
  · simp [symmetricRoot, Matrix.single, Ne.symm hij] at he

theorem symmetricRoot_weight (a : I → ℂ) (i j : I) :
    symmetricMatrixAction (Matrix.diagonal a) (symmetricRoot i j) =
      (a i + a j) • symmetricRoot i j := by
  apply Subtype.ext
  ext k l
  simp only [symmetricMatrixAction_val, symmetricRoot, Matrix.add_apply,
    Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul, Matrix.single,
    Matrix.of_apply]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    by_cases hjk : j = k <;> by_cases hil : i = l <;>
      simp [hik, hjl, hjk, hil] <;> subst_vars <;> simp_all <;> ring

theorem symplecticUpper_root_weight (a : I → ℂ) (i j : I) :
    ⁅symplecticLevi (Matrix.diagonal a), symplecticUpper (symmetricRoot i j)⁆ =
      (a i + a j) • symplecticUpper (symmetricRoot i j) := by
  rw [symplecticUpper_lie, symmetricRoot_weight, map_smul]

theorem symplecticUpper_root_ne_zero (i j : I) :
    symplecticUpper (symmetricRoot i j) ≠ 0 := by
  intro h
  apply symmetricRoot_ne_zero i j
  apply symplecticUpper_injective
  simpa only [map_zero] using h

theorem folded_symplectic_character_trace {d e : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ) :
    (e : ℂ) * Matrix.trace A + (d : ℂ) * Matrix.trace B +
        LinearMap.trace ℂ (symplecticUpperSpace (Fin d)) (symplecticUpperAdjoint A) +
        LinearMap.trace ℂ (symplecticUpperSpace (Fin e)) (symplecticUpperAdjoint B) =
      ((d : ℂ) + e + 1) * (Matrix.trace A + Matrix.trace B) := by
  rw [symplecticUpperAdjoint_trace, symplecticUpperAdjoint_trace]
  simp only [Fintype.card_fin]
  ring

end ClassicalFPP.SectionFour
