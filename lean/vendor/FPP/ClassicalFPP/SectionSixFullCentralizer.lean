import ClassicalFPP.SectionSixZeroCentralizer
import ClassicalFPP.SectionSixUnitaryGroupBlocks
import ClassicalFPP.SectionSixRealificationDeterminant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The zero orthogonal factor and all positive unitary rotation factors. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

def realLieProductEquiv {A B C D : Type*}
    [LieRing A] [LieAlgebra ℝ A] [LieRing B] [LieAlgebra ℝ B]
    [LieRing C] [LieAlgebra ℝ C] [LieRing D] [LieAlgebra ℝ D]
    (e : A ≃ₗ⁅ℝ⁆ B) (f : C ≃ₗ⁅ℝ⁆ D) : (A × C) ≃ₗ⁅ℝ⁆ B × D where
  __ := e.toLinearEquiv.prodCongr f.toLinearEquiv
  map_lie' {X Y} := Prod.ext (e.map_lie X.1 Y.1) (f.map_lie X.2 Y.2)

variable {Z B : Type*} [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
  {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]

def fullRotationForm (D₀ : Matrix Z Z ℝ) (D : ∀ b, Matrix (I b) (I b) ℝ) :
    Matrix (Z ⊕ (Sigma I ⊕ Sigma I)) (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ :=
  Matrix.fromBlocks D₀ 0 0 (doubledRealForm (Matrix.blockDiagonal' D))

def fullRotationOperator (c : B → ℝ) :
    Matrix (Z ⊕ (Sigma I ⊕ Sigma I)) (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ :=
  zeroRotationExtension (weightedRotation (fun i : Sigma I ↦ c i.1))

def orthogonalAllBlocksLieEquiv (D₀ : Matrix Z Z ℝ) (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (skewAdjointMatricesLieSubalgebra D₀ × ∀ b, unitarySignatureLie (D b)) ≃ₗ⁅ℝ⁆
      orthogonalMatrixCentralizer (fullRotationForm D₀ D) (fullRotationOperator c) :=
  (realLieProductEquiv LieEquiv.refl (orthogonalPositiveBlocksEquiv D c hc hpos)).trans
    (zeroCentralizerLieEquiv D₀ (doubledRealForm (Matrix.blockDiagonal' D))
      (weightedRotation (fun i : Sigma I ↦ c i.1))
      (weightedRotationInverse (fun i : Sigma I ↦ c i.1))
      (weightedRotation_mul_inverse _ (fun i ↦ ne_of_gt (hpos i.1)))
      (weightedRotation_inverse_mul _ (fun i ↦ ne_of_gt (hpos i.1))))

theorem orthogonalAllBlocksLieEquiv_apply (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (I b) (I b) ℝ) (c : B → ℝ)
    (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (X : skewAdjointMatricesLieSubalgebra D₀ × ∀ b, unitarySignatureLie (D b)) :
    (orthogonalAllBlocksLieEquiv D₀ D c hc hpos X).val =
      Matrix.fromBlocks X.1.val 0 0
        (complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦ (X.2 b).val))) := rfl

def orthogonalAllBlocksGroupEquiv (D₀ : Matrix Z Z ℝ) (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (starFormPreservingUnits D₀ × ∀ b, unitarySignatureGroup (D b)) ≃*
      orthogonalMatrixCentralizerGroup (fullRotationForm D₀ D) (fullRotationOperator c) :=
  (MulEquiv.prodCongr (MulEquiv.refl _) (orthogonalPositiveBlockGroupsEquiv D c hc hpos)).trans
    (zeroCentralizerGroupEquiv D₀ (doubledRealForm (Matrix.blockDiagonal' D))
      (weightedRotation (fun i : Sigma I ↦ c i.1))
      (weightedRotationInverse (fun i : Sigma I ↦ c i.1))
      (weightedRotation_mul_inverse _ (fun i ↦ ne_of_gt (hpos i.1)))
      (weightedRotation_inverse_mul _ (fun i ↦ ne_of_gt (hpos i.1))))

theorem orthogonalAllBlocksGroupEquiv_apply (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (I b) (I b) ℝ) (c : B → ℝ)
    (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : starFormPreservingUnits D₀ × ∀ b, unitarySignatureGroup (D b)) :
    ((orthogonalAllBlocksGroupEquiv D₀ D c hc hpos g).val :
        Matrix (Z ⊕ (Sigma I ⊕ Sigma I)) (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ) =
      Matrix.fromBlocks (g.1.val : Matrix Z Z ℝ) 0 0
        (complexMatrixRealification (Matrix.blockDiagonal'
          (fun b ↦ ((g.2 b).val : Matrix (I b) (I b) ℂ)))) := rfl

theorem blockDiagonal_det_ne_zero (D : ∀ b, Matrix (I b) (I b) ℝ)
    (hD : ∀ b, (D b).det ≠ 0) : (Matrix.blockDiagonal' D).det ≠ 0 := by
  have he : Matrix.blockDiagonal' D * Matrix.blockDiagonal' (fun b ↦ (D b)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    have hh : (fun b ↦ D b * (D b)⁻¹) = (1 : ∀ b, Matrix (I b) (I b) ℝ) :=
      funext (fun b ↦ Matrix.mul_nonsing_inv (D b) (isUnit_iff_ne_zero.mpr (hD b)))
    rw [hh]
    exact Matrix.blockDiagonal'_one
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hh
  exact left_ne_zero_of_mul_eq_one hh

theorem orthogonalAllBlocksGroupEquiv_det (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (I b) (I b) ℝ) (hD : ∀ b, (D b).det ≠ 0)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : starFormPreservingUnits D₀ × ∀ b, unitarySignatureGroup (D b)) :
    (((orthogonalAllBlocksGroupEquiv D₀ D c hc hpos g).val :
        Matrix (Z ⊕ (Sigma I ⊕ Sigma I)) (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ)).det =
      (g.1.val : Matrix Z Z ℝ).det := by
  rw [orthogonalAllBlocksGroupEquiv_apply, Matrix.det_fromBlocks_zero₂₁]
  have hdet := orthogonalWeightedGroup_det_one (Matrix.blockDiagonal' D)
    (blockDiagonal_det_ne_zero D hD) (fun i : Sigma I ↦ c i.1) (fun i ↦ hpos i.1)
    (orthogonalPositiveBlockGroupsEquiv D c hc hpos g.2)
  change (g.1.val : Matrix Z Z ℝ).det *
    ((orthogonalPositiveBlockGroupsEquiv D c hc hpos g.2).val :
      Matrix (Sigma I ⊕ Sigma I) (Sigma I ⊕ Sigma I) ℝ).det = _
  rw [hdet, mul_one]

theorem fullCentralizer_det_eq_zeroBlock_det (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (I b) (I b) ℝ) (hD : ∀ b, (D b).det ≠ 0)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : orthogonalMatrixCentralizerGroup (fullRotationForm D₀ D) (fullRotationOperator c)) :
    (g.val : Matrix (Z ⊕ (Sigma I ⊕ Sigma I)) (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ).det =
      (g.val : Matrix (Z ⊕ (Sigma I ⊕ Sigma I)) (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ).toBlocks₁₁.det := by
  obtain ⟨u, rfl⟩ := (orthogonalAllBlocksGroupEquiv D₀ D c hc hpos).surjective g
  rw [orthogonalAllBlocksGroupEquiv_det D₀ D hD]
  rfl

end ClassicalFPP.SectionSix
