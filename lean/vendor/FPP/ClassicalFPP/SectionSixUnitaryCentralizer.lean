import ClassicalFPP.SectionSixMatrixParts
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexMatrixRealification

/-! The unitary Lie algebra as an actual orthogonal rotation centralizer. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "C[" ι "]" => Matrix ι ι ℂ
local notation "M[" ι "]" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

def doubledRealForm (D : Matrix I I ℝ) : M[I] := Matrix.fromBlocks D 0 0 D

theorem realification_real_matrix (D : Matrix I I ℝ) :
    complexMatrixRealification (D.map (algebraMap ℝ ℂ)) = doubledRealForm D := by
  ext (i | i) (j | j) <;> simp [complexMatrixRealification, doubledRealForm]

def realMatrixCentralizer (T : M[I]) : LieSubalgebra ℝ M[I] where
  carrier := {X | ⁅T, X⁆ = 0}
  zero_mem' := lie_zero T
  add_mem' := by
    intro X Y hX hY
    change ⁅T, X + Y⁆ = 0
    rw [lie_add, hX, hY, add_zero]
  smul_mem' := by
    intro c X hX
    change ⁅T, c • X⁆ = 0
    rw [lie_smul, hX, smul_zero]
  lie_mem' := by
    intro X Y hX hY
    change ⁅T, ⁅X, Y⁆⁆ = 0
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]

def unitarySignatureLie (D : Matrix I I ℝ) : LieSubalgebra ℝ C[I] :=
  (skewAdjointMatricesLieSubalgebra (doubledRealForm D)).comap
    complexMatrixRealification.toLieHom

theorem mem_unitarySignatureLie_iff (D : Matrix I I ℝ) (X : C[I]) :
    X ∈ unitarySignatureLie D ↔
      star X * D.map (algebraMap ℝ ℂ) + D.map (algebraMap ℝ ℂ) * X = 0 := by
  change complexMatrixRealification X ∈ skewAdjointMatricesLieSubalgebra (doubledRealForm D) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  have he : complexMatrixRealification
      (star X * D.map (algebraMap ℝ ℂ) + D.map (algebraMap ℝ ℂ) * X) =
      (complexMatrixRealification X)ᵀ * doubledRealForm D +
        doubledRealForm D * complexMatrixRealification X := by
    rw [map_add, map_mul, map_mul, complexMatrixRealification_star, realification_real_matrix]
  constructor
  · intro h
    apply complexMatrixRealification_injective
    rw [map_zero, he, h]
    simp
  · intro h
    have hz := congrArg complexMatrixRealification h
    rw [he, map_zero] at hz
    change (complexMatrixRealification X)ᵀ * doubledRealForm D =
      doubledRealForm D * (-complexMatrixRealification X)
    simpa only [Matrix.mul_neg] using (eq_neg_of_add_eq_zero_left hz)

def orthogonalRotationCentralizer (D : Matrix I I ℝ) : LieSubalgebra ℝ M[I] :=
  skewAdjointMatricesLieSubalgebra (doubledRealForm D) ⊓ realMatrixCentralizer (Matrix.J I ℝ)

theorem exists_realification_of_commute_J (M : M[I]) (hM : Commute M (Matrix.J I ℝ)) :
    ∃ X : C[I], complexMatrixRealification X = M := by
  have he : Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
      Matrix.fromBlocks 0 (-1) 1 0 =
      Matrix.fromBlocks 0 (-1) 1 0 *
        Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hM.eq
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at he
  have hB : M.toBlocks₁₂ = -M.toBlocks₂₁ := by
    simpa using congrArg Matrix.toBlocks₁₁ he
  have hD : M.toBlocks₂₂ = M.toBlocks₁₁ := by
    simpa using congrArg Matrix.toBlocks₂₁ he
  let X : C[I] := fun i j ↦ ⟨M.toBlocks₁₁ i j, M.toBlocks₂₁ i j⟩
  refine ⟨X, ?_⟩
  change Matrix.fromBlocks M.toBlocks₁₁ (-M.toBlocks₂₁) M.toBlocks₂₁ M.toBlocks₁₁ = M
  apply Matrix.ext_iff_blocks.mpr
  exact ⟨rfl, hB.symm, rfl, hD.symm⟩

def unitaryRotationCentralizerHom (D : Matrix I I ℝ) :
    unitarySignatureLie D →ₗ⁅ℝ⁆ orthogonalRotationCentralizer D where
  toFun X := ⟨complexMatrixRealification X.val, X.property, by
    change ⁅Matrix.J I ℝ, complexMatrixRealification X.val⁆ = 0
    change Matrix.J I ℝ * complexMatrixRealification X.val -
      complexMatrixRealification X.val * Matrix.J I ℝ = 0
    exact sub_eq_zero.mpr (complexMatrixRealification_commute_J X.val).eq.symm⟩
  map_add' X Y := Subtype.ext (map_add complexMatrixRealification X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul complexMatrixRealification c X.val)
  map_lie' {X Y} := by
    apply Subtype.ext
    change complexMatrixRealification ⁅X.val, Y.val⁆ =
      ⁅complexMatrixRealification X.val, complexMatrixRealification Y.val⁆
    exact (complexMatrixRealification (ι := I)).toLieHom.map_lie X.val Y.val

theorem unitaryRotationCentralizerHom_bijective (D : Matrix I I ℝ) :
    Function.Bijective (unitaryRotationCentralizerHom D) := by
  constructor
  · intro X Y he
    apply Subtype.ext
    exact complexMatrixRealification_injective (congrArg Subtype.val he)
  · intro M
    have hM : Commute M.val (Matrix.J I ℝ) := by
      apply Eq.symm
      exact sub_eq_zero.mp (show Matrix.J I ℝ * M.val - M.val * Matrix.J I ℝ = 0 from M.property.2)
    obtain ⟨X, hX⟩ := exists_realification_of_commute_J M.val hM
    have hU : X ∈ unitarySignatureLie D := by
      change complexMatrixRealification X ∈ skewAdjointMatricesLieSubalgebra (doubledRealForm D)
      rw [hX]
      exact M.property.1
    exact ⟨⟨X, hU⟩, Subtype.ext hX⟩

def unitaryRotationCentralizerEquiv (D : Matrix I I ℝ) :
    unitarySignatureLie D ≃ₗ⁅ℝ⁆ orthogonalRotationCentralizer D :=
  LieEquiv.ofBijective (unitaryRotationCentralizerHom D) (unitaryRotationCentralizerHom_bijective D)

theorem unitaryRotationCentralizerEquiv_apply (D : Matrix I I ℝ) (X : unitarySignatureLie D) :
    (unitaryRotationCentralizerEquiv D X).val = complexMatrixRealification X.val := rfl

end ClassicalFPP.SectionSix
