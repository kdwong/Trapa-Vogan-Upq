import ClassicalFPP.SectionFourSymplecticGroupCharacter
import ClassicalFPP.SectionFourDualPieriRoots

/-! The two noncompact summands in symplectic matrix coordinates. -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "M" => Matrix I I ℂ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp I ℂ

theorem symplectic_offDiagonal_blocks_symmetric (X : 𝔰𝔭) :
    X.val.toBlocks₁₂.IsSymm ∧ X.val.toBlocks₂₁.IsSymm := by
  have h := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at h
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  change X.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X.val) at h
  rw [← Matrix.fromBlocks_toBlocks X.val] at h
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, add_zero, zero_add] at h
  have hb := congrArg Matrix.toBlocks₂₂ h
  have hc := congrArg Matrix.toBlocks₁₁ h
  simp only [Matrix.toBlocks_fromBlocks₂₂] at hb
  simp only [Matrix.toBlocks_fromBlocks₁₁] at hc
  exact ⟨neg_injective hb, hc⟩

def symplecticUpperBlock : 𝔰𝔭 →ₗ[ℂ] symmetricMatrices I where
  toFun X := ⟨X.val.toBlocks₁₂, (symplectic_offDiagonal_blocks_symmetric X).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def symplecticLowerBlock : 𝔰𝔭 →ₗ[ℂ] symmetricMatrices I where
  toFun X := ⟨X.val.toBlocks₂₁, (symplectic_offDiagonal_blocks_symmetric X).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def symplecticLower : symmetricMatrices I →ₗ[ℂ] 𝔰𝔭 where
  toFun B := ⟨Matrix.fromBlocks 0 0 B.val 0, by
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule]
    change (Matrix.fromBlocks (0 : M) 0 B.val 0).transpose * Matrix.J I ℂ =
      Matrix.J I ℂ * (-Matrix.fromBlocks (0 : M) 0 B.val 0)
    simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_neg, B.property.eq]⟩
  map_add' B C := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_add]
  map_smul' c B := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_smul]

theorem symplecticLower_injective : Function.Injective (symplecticLower (I := I)) := by
  intro B C h
  apply Subtype.ext
  ext i j
  exact congrArg (fun X : 𝔰𝔭 ↦ X.val (.inr i) (.inl j)) h

theorem symplecticLower_lie (A : M) (B : symmetricMatrices I) :
    ⁅symplecticLevi A, symplecticLower B⁆ = symplecticLower (dualSymmetricMatrixAction A B) := by
  apply Subtype.ext
  change symplecticLeviMatrix A * Matrix.fromBlocks 0 0 B.val 0 -
    Matrix.fromBlocks 0 0 B.val 0 * symplecticLeviMatrix A =
      Matrix.fromBlocks 0 0 (dualSymmetricMatrixAction A B).val 0
  rw [dualSymmetricMatrixAction_val]
  simp [symplecticLeviMatrix, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add, add_comm]

def symplecticNoncompactSpace (I : Type*) [Fintype I] [LinearOrder I] :
    Submodule ℂ (LieAlgebra.Symplectic.sp I ℂ) where
  carrier := {X | X.val.toBlocks₁₁ = 0 ∧ X.val.toBlocks₂₂ = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {X Y} hX hY := by
    constructor <;> ext i j
    · change X.val (.inl i) (.inl j) + Y.val (.inl i) (.inl j) = 0
      have hx := congrFun (congrFun hX.1 i) j
      have hy := congrFun (congrFun hY.1 i) j
      change X.val (.inl i) (.inl j) = 0 at hx
      change Y.val (.inl i) (.inl j) = 0 at hy
      rw [hx, hy, add_zero]
    · change X.val (.inr i) (.inr j) + Y.val (.inr i) (.inr j) = 0
      have hx := congrFun (congrFun hX.2 i) j
      have hy := congrFun (congrFun hY.2 i) j
      change X.val (.inr i) (.inr j) = 0 at hx
      change Y.val (.inr i) (.inr j) = 0 at hy
      rw [hx, hy, add_zero]
  smul_mem' c X hX := by
    constructor <;> ext i j
    · change c • X.val (.inl i) (.inl j) = 0
      have hx := congrFun (congrFun hX.1 i) j
      change X.val (.inl i) (.inl j) = 0 at hx
      rw [hx, smul_zero]
    · change c • X.val (.inr i) (.inr j) = 0
      have hx := congrFun (congrFun hX.2 i) j
      change X.val (.inr i) (.inr j) = 0 at hx
      rw [hx, smul_zero]

def symplecticNoncompactPair :
    (symmetricMatrices I × symmetricMatrices I) →ₗ[ℂ] symplecticNoncompactSpace I where
  toFun BC := ⟨symplecticUpper BC.1 + symplecticLower BC.2, by
    constructor <;> ext i j <;> simp [symplecticUpper, symplecticLower,
      Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]⟩
  map_add' X Y := by
    apply Subtype.ext
    change symplecticUpper (X.1 + Y.1) + symplecticLower (X.2 + Y.2) =
      (symplecticUpper X.1 + symplecticLower X.2) +
        (symplecticUpper Y.1 + symplecticLower Y.2)
    simp only [map_add]
    abel
  map_smul' c X := by
    apply Subtype.ext
    change symplecticUpper (c • X.1) + symplecticLower (c • X.2) =
      c • (symplecticUpper X.1 + symplecticLower X.2)
    simp only [map_smul, smul_add]

theorem symplecticNoncompact_decomposition (X : symplecticNoncompactSpace I) :
    symplecticUpper (symplecticUpperBlock X.val) +
      symplecticLower (symplecticLowerBlock X.val) = X.val := by
  apply Subtype.ext
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [symplecticUpper, symplecticLower, Matrix.toBlocks₁₁] using
        (congrFun (congrFun X.property.1 i) j).symm
    | inr j => simp [symplecticUpper, symplecticLower, symplecticUpperBlock,
        Matrix.toBlocks₁₂]
  | inr i =>
    cases j with
    | inl j => simp [symplecticUpper, symplecticLower, symplecticLowerBlock,
        Matrix.toBlocks₂₁]
    | inr j => simpa [symplecticUpper, symplecticLower, Matrix.toBlocks₂₂] using
        (congrFun (congrFun X.property.2 i) j).symm

def symplecticNoncompactEquiv :
    (symmetricMatrices I × symmetricMatrices I) ≃ₗ[ℂ] symplecticNoncompactSpace I :=
  { symplecticNoncompactPair with
    invFun X := (symplecticUpperBlock X.val, symplecticLowerBlock X.val)
    left_inv := by
      intro BC
      rcases BC with ⟨B, C⟩
      apply Prod.ext <;> apply Subtype.ext <;> ext i j <;> simp [symplecticNoncompactPair,
        symplecticUpper, symplecticLower, symplecticUpperBlock, symplecticLowerBlock,
        Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
    right_inv X := Subtype.ext (symplecticNoncompact_decomposition X) }

def dualSymmetricCongruence (g : Matrix.GeneralLinearGroup I ℂ) :
    Module.End ℂ (symmetricMatrices I) :=
  symmetricCongruence (g⁻¹).val.transpose

theorem symplecticLower_group_conjugation (g : Matrix.GeneralLinearGroup I ℂ)
    (B : symmetricMatrices I) :
    symplecticLeviGroupMatrix g * (symplecticLower B).val * symplecticLeviGroupMatrix g⁻¹ =
      (symplecticLower (dualSymmetricCongruence g B)).val := by
  simp [symplecticLeviGroupMatrix, symplecticLower, dualSymmetricCongruence,
    symmetricCongruence, Matrix.fromBlocks_multiply]

theorem dualSymmetricCongruence_trace_pairing (g : Matrix.GeneralLinearGroup I ℂ)
    (B C : symmetricMatrices I) :
    Matrix.trace ((dualSymmetricCongruence g B).val *
      (symmetricCongruence g.val C).val) = Matrix.trace (B.val * C.val) := by
  change Matrix.trace (((g⁻¹).val.transpose * B.val * (g⁻¹).val) *
    (g.val * C.val * g.val.transpose)) = _
  calc
    _ = Matrix.trace ((g⁻¹).val.transpose * (B.val * C.val) * g.val.transpose) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (g⁻¹).val g.val, g.inv_mul,
        Matrix.one_mul]
    _ = _ := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        g.inv_mul, Matrix.transpose_one, Matrix.one_mul]

end ClassicalFPP.SectionFour
