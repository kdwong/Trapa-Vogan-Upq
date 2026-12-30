import ClassicalFPP.SectionFiveQuaternionicCartan

/-! The two compact symplectic blocks in the original signature matrix algebra. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "Idx" => (I ⊕ J) ⊕ (I ⊕ J)
local notation "spI" => LieAlgebra.Symplectic.sp I ℂ
local notation "spJ" => LieAlgebra.Symplectic.sp J ℂ
local notation "spIJ" => LieAlgebra.Symplectic.sp (I ⊕ J) ℂ
local notation "H" => (doubledRealForm (Matrix.diagonal (signaturePlaneSign I J))).map (algebraMap ℝ ℂ)

def quaternionicCompactBlockCoordinates : Matrix Idx Idx ℂ ≃ₐ[ℂ]
    Matrix ((I ⊕ I) ⊕ (J ⊕ J)) ((I ⊕ I) ⊕ (J ⊕ J)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumSumSumComm I J I J)

/-- The same block reindexing over an arbitrary commutative coefficient ring. -/
def quaternionicCompactBlockCoordinatesRing (S : Type*) [CommRing S] :
    Matrix Idx Idx S ≃ₐ[S]
      Matrix ((I ⊕ I) ⊕ (J ⊕ J)) ((I ⊕ I) ⊕ (J ⊕ J)) S :=
  Matrix.reindexAlgEquiv S S (Equiv.sumSumSumComm I J I J)

theorem quaternionicCompactBlockCoordinatesRing_J (S : Type*) [CommRing S] :
    quaternionicCompactBlockCoordinatesRing I J S (Matrix.J (I ⊕ J) S) =
      Matrix.fromBlocks (Matrix.J I S) 0 0 (Matrix.J J S) := by
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [quaternionicCompactBlockCoordinatesRing, Matrix.J, Matrix.fromBlocks,
      Matrix.one_apply]

local notation "E" => quaternionicCompactBlockCoordinates I J

private theorem blocks_transpose (X : Matrix Idx Idx ℂ) : E X.transpose = (E X).transpose := rfl

theorem quaternionicCompactBlockCoordinates_J :
    E (Matrix.J (I ⊕ J) ℂ) = Matrix.fromBlocks (Matrix.J I ℂ) 0 0 (Matrix.J J ℂ) := by
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [quaternionicCompactBlockCoordinates, Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

theorem quaternionicCompactBlockCoordinates_signature :
    E H = Matrix.fromBlocks 1 0 0 (-1) := by
  rw [quaternionicSignatureForm_complex]
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [quaternionicCompactBlockCoordinates, signaturePlaneSign, Matrix.fromBlocks,
      Matrix.one_apply, Matrix.diagonal_apply]
  all_goals split_ifs <;> norm_num

theorem quaternionicCompactBlock_mem_iff (A : Matrix (I ⊕ I) (I ⊕ I) ℂ)
    (B : Matrix (J ⊕ J) (J ⊕ J) ℂ) :
    (E).symm (Matrix.fromBlocks A 0 0 B) ∈ spIJ ↔ A ∈ spI ∧ B ∈ spJ := by
  simp only [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change ((E).symm (Matrix.fromBlocks A 0 0 B)).transpose * Matrix.J (I ⊕ J) ℂ =
    Matrix.J (I ⊕ J) ℂ * (-((E).symm (Matrix.fromBlocks A 0 0 B))) ↔
      A.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-A) ∧
        B.transpose * Matrix.J J ℂ = Matrix.J J ℂ * (-B)
  rw [← (E).injective.eq_iff]
  simp only [map_mul, map_neg, blocks_transpose, quaternionicCompactBlockCoordinates_J,
    AlgEquiv.apply_symm_apply, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    neg_zero, zero_add, add_zero, Matrix.fromBlocks_inj, true_and]

def quaternionicCompactBlockLieHom : (spI × spJ) →ₗ⁅ℂ⁆ spIJ where
  toFun X := ⟨(E).symm (Matrix.fromBlocks X.1.val 0 0 X.2.val),
    (quaternionicCompactBlock_mem_iff I J _ _).mpr ⟨X.1.property, X.2.property⟩⟩
  map_add' X Y := by
    apply Subtype.ext
    change (E).symm (Matrix.fromBlocks (X.1.val + Y.1.val) 0 0 (X.2.val + Y.2.val)) =
      (E).symm (Matrix.fromBlocks X.1.val 0 0 X.2.val) + (E).symm (Matrix.fromBlocks Y.1.val 0 0 Y.2.val)
    rw [← map_add]
    congr 1
    simp [Matrix.fromBlocks_add]
  map_smul' c X := by
    apply Subtype.ext
    change (E).symm (Matrix.fromBlocks (c • X.1.val) 0 0 (c • X.2.val)) =
      c • (E).symm (Matrix.fromBlocks X.1.val 0 0 X.2.val)
    rw [← map_smul]
    congr 1
    simp [Matrix.fromBlocks_smul]
  map_lie' {X Y} := by
    apply Subtype.ext
    change (E).symm (Matrix.fromBlocks (X.1.val * Y.1.val - Y.1.val * X.1.val) 0 0
      (X.2.val * Y.2.val - Y.2.val * X.2.val)) =
        (E).symm (Matrix.fromBlocks X.1.val 0 0 X.2.val) * (E).symm (Matrix.fromBlocks Y.1.val 0 0 Y.2.val) -
          (E).symm (Matrix.fromBlocks Y.1.val 0 0 Y.2.val) * (E).symm (Matrix.fromBlocks X.1.val 0 0 X.2.val)
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    simp [Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_neg]

theorem quaternionicCompactBlockLieHom_injective : Function.Injective (quaternionicCompactBlockLieHom I J) := by
  intro X Y h
  have hm := congrArg (fun Z : spIJ ↦ E Z.val) h
  change E ((E).symm (Matrix.fromBlocks X.1.val 0 0 X.2.val)) =
    E ((E).symm (Matrix.fromBlocks Y.1.val 0 0 Y.2.val)) at hm
  simp only [AlgEquiv.apply_symm_apply] at hm
  exact Prod.ext (Subtype.ext (congrArg Matrix.toBlocks₁₁ hm))
    (Subtype.ext (congrArg Matrix.toBlocks₂₂ hm))

theorem quaternionicCompactBlockLieHom_range_iff (X : spIJ) :
    X ∈ (quaternionicCompactBlockLieHom I J).range ↔ H * X.val * H = X.val := by
  constructor
  · rintro ⟨Y, rfl⟩
    change H * (E).symm (Matrix.fromBlocks Y.1.val 0 0 Y.2.val) * H =
      (E).symm (Matrix.fromBlocks Y.1.val 0 0 Y.2.val)
    apply (E).injective
    simp only [map_mul, quaternionicCompactBlockCoordinates_signature, AlgEquiv.apply_symm_apply]
    simp [Matrix.fromBlocks_multiply]
  · intro h
    let Y := E X.val
    let D : Matrix ((I ⊕ I) ⊕ (J ⊕ J)) ((I ⊕ I) ⊕ (J ⊕ J)) ℂ := Matrix.fromBlocks 1 0 0 (-1)
    have hf : D * Y * D = Y := by
      simpa only [map_mul, quaternionicCompactBlockCoordinates_signature] using congrArg E h
    have hc : D * Y * D = Matrix.fromBlocks Y.toBlocks₁₁ (-Y.toBlocks₁₂) (-Y.toBlocks₂₁) Y.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y]
      simp [D, Matrix.fromBlocks_multiply]
    have h12 := congrArg Matrix.toBlocks₁₂ (hc.symm.trans hf)
    have h21 := congrArg Matrix.toBlocks₂₁ (hc.symm.trans hf)
    have hz12 : Y.toBlocks₁₂ = 0 := by
      apply Matrix.ext
      intro i j
      exact CharZero.neg_eq_self_iff.mp (congrFun (congrFun h12 i) j)
    have hz21 : Y.toBlocks₂₁ = 0 := by
      apply Matrix.ext
      intro i j
      exact CharZero.neg_eq_self_iff.mp (congrFun (congrFun h21 i) j)
    have he : Matrix.fromBlocks Y.toBlocks₁₁ 0 0 Y.toBlocks₂₂ = Y := by
      calc
        _ = Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ := by rw [hz12, hz21]
        _ = Y := Matrix.fromBlocks_toBlocks Y
    have hX : (E).symm (Matrix.fromBlocks Y.toBlocks₁₁ 0 0 Y.toBlocks₂₂) = X.val := by
      rw [he]
      exact (E).symm_apply_apply _
    have hAB := (quaternionicCompactBlock_mem_iff I J Y.toBlocks₁₁ Y.toBlocks₂₂).mp
      (by rw [hX]; exact X.property)
    exact ⟨(⟨Y.toBlocks₁₁, hAB.1⟩, ⟨Y.toBlocks₂₂, hAB.2⟩), Subtype.ext hX⟩

end ClassicalFPP.SectionFive
