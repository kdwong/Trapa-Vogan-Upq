import ClassicalFPP.SectionSixUnitaryRealForm
import ClassicalFPP.SectionSixSignatureLevels
import ClassicalFPP.RetainedComplexEnvelopingAdjoint

/-! The full matrix Lie algebra as the actual complexification of the unitary factor. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

def unitaryScalarExtensionLinear (D : Matrix J J ℝ) :
    (ℂ ⊗[ℝ] unitarySignatureLie D) →ₗ[ℂ] Matrix J J ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (unitarySignatureLie D →ₗ[ℝ] Matrix J J ℂ)).flip
      (unitarySignatureLie D).incl.toLinearMap)

theorem unitaryScalarExtensionLinear_tmul (D : Matrix J J ℝ) (c : ℂ)
    (X : unitarySignatureLie D) :
    unitaryScalarExtensionLinear D (c ⊗ₜ[ℝ] X) = c • X.val := by
  simp [unitaryScalarExtensionLinear]

def unitaryComplexificationMap (D : Matrix J J ℝ) :
    (ℂ ⊗[ℝ] unitarySignatureLie D) →ₗ⁅ℂ⁆ Matrix J J ℂ where
  toLinearMap := unitaryScalarExtensionLinear D
  map_lie' {x y} := by
    change unitaryScalarExtensionLinear D ⁅x, y⁆ =
      ⁅unitaryScalarExtensionLinear D x, unitaryScalarExtensionLinear D y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | tmul b Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul,
          unitaryScalarExtensionLinear_tmul, unitaryScalarExtensionLinear_tmul,
          unitaryScalarExtensionLinear_tmul]
        change (a * b) • ⁅X.val, Y.val⁆ = ⁅a • X.val, b • Y.val⁆
        rw [smul_lie, lie_smul, smul_smul]
      | add y z hy hz => rw [lie_add (a ⊗ₜ[ℝ] X) y z, map_add, map_add, lie_add, hy, hz]
    | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz]

theorem unitaryComplexificationMap_tmul (D : Matrix J J ℝ) (c : ℂ)
    (X : unitarySignatureLie D) :
    unitaryComplexificationMap D (c ⊗ₜ[ℝ] X) = c • X.val :=
  unitaryScalarExtensionLinear_tmul D c X

theorem unitaryComplexificationMap_bijective (D : Matrix J J ℝ)
    (hDstar : star (D.map (algebraMap ℝ ℂ)) = D.map (algebraMap ℝ ℂ))
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1) :
    Function.Bijective (unitaryComplexificationMap D) := by
  constructor
  · apply (injective_iff_map_eq_zero (unitaryComplexificationMap D)).mpr
    intro z hz
    let X := complexificationPart Complex.reLm z
    let Y := complexificationPart Complex.imLm z
    have he : z = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := complexification_eq_parts z
    have hm : X.val + Complex.I • Y.val = 0 := by
      rw [he, map_add, unitaryComplexificationMap_tmul,
        unitaryComplexificationMap_tmul, one_smul] at hz
      exact hz
    obtain ⟨hX, hY⟩ := unitarySignature_real_add_imag_eq_zero D hD X Y hm
    rw [he, hX, hY, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  · intro M
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] unitarySignatureRealPart D hDstar hD M +
      Complex.I ⊗ₜ[ℝ] unitarySignatureImagPart D hDstar hD M, ?_⟩
    rw [map_add, unitaryComplexificationMap_tmul, unitaryComplexificationMap_tmul, one_smul]
    exact (unitarySignature_matrix_eq_parts D hDstar hD M).symm

def unitaryComplexificationEquiv (D : Matrix J J ℝ)
    (hDstar : star (D.map (algebraMap ℝ ℂ)) = D.map (algebraMap ℝ ℂ))
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1) :
    (ℂ ⊗[ℝ] unitarySignatureLie D) ≃ₗ⁅ℂ⁆ Matrix J J ℂ :=
  LieEquiv.ofBijective (unitaryComplexificationMap D)
    (unitaryComplexificationMap_bijective D hDstar hD)

theorem unitaryComplexificationEquiv_tmul (D : Matrix J J ℝ)
    (hDstar : star (D.map (algebraMap ℝ ℂ)) = D.map (algebraMap ℝ ℂ))
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
    (c : ℂ) (X : unitarySignatureLie D) :
    unitaryComplexificationEquiv D hDstar hD (c ⊗ₜ[ℝ] X) = c • X.val :=
  unitaryComplexificationMap_tmul D c X

theorem unitaryComplexificationMap_conjugation (D : Matrix J J ℝ)
    (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
    (z : ℂ ⊗[ℝ] unitarySignatureLie D) :
    unitaryComplexificationMap D (complexificationConjugation (unitarySignatureLie D) z) =
      unitarySignatureConjugation D (unitaryComplexificationMap D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul c X =>
    rw [complexificationConjugation_tmul, unitaryComplexificationMap_tmul,
      unitaryComplexificationMap_tmul, (unitarySignatureConjugation D).map_smulₛₗ,
      (unitarySignatureConjugation_fixed_iff D hD X.val).mpr X.property]

theorem rotationLevelForm_complex_star {L : Type*} [Fintype L] [DecidableEq L]
    (c d : L → ℝ) (v : RotationPositiveLevel c) :
    star ((rotationLevelForm c d v).map (algebraMap ℝ ℂ)) =
      (rotationLevelForm c d v).map (algebraMap ℝ ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.star_apply, Matrix.map_apply, rotationLevelForm]
  · simp [Matrix.star_apply, Matrix.map_apply, rotationLevelForm, hij, Ne.symm hij]

theorem rotationLevelForm_complex_square {L : Type*} [Fintype L] [DecidableEq L]
    (c d : L → ℝ) (hd : ∀ i, d i * d i = 1) (v : RotationPositiveLevel c) :
    (rotationLevelForm c d v).map (algebraMap ℝ ℂ) *
      (rotationLevelForm c d v).map (algebraMap ℝ ℂ) = 1 := by
  rw [rotationLevelForm, Matrix.diagonal_map (map_zero (algebraMap ℝ ℂ)),
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change (algebraMap ℝ ℂ) (d i.val) * (algebraMap ℝ ℂ) (d i.val) = 1
  rw [← map_mul, hd, map_one]

variable (I K : Type*) [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem signaturePlaneSign_square (i : I ⊕ K) :
    signaturePlaneSign I K i * signaturePlaneSign I K i = 1 := by
  rcases i with i | k <;> norm_num [signaturePlaneSign]

def signatureUnitaryLevelComplexificationEquiv (a : I → ℝ) (b : K → ℝ)
    (v : RotationPositiveLevel (Sum.elim a b)) :
    (ℂ ⊗[ℝ] unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v))
      ≃ₗ⁅ℂ⁆ Matrix (RotationLevelIndex (Sum.elim a b) v) (RotationLevelIndex (Sum.elim a b) v) ℂ :=
  unitaryComplexificationEquiv _ (rotationLevelForm_complex_star _ _ _)
    (rotationLevelForm_complex_square _ _ (signaturePlaneSign_square I K) _)

theorem signatureUnitaryLevelComplexificationEquiv_tmul (a : I → ℝ) (b : K → ℝ)
    (v : RotationPositiveLevel (Sum.elim a b)) (c : ℂ)
    (X : unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) :
    signatureUnitaryLevelComplexificationEquiv I K a b v (c ⊗ₜ[ℝ] X) = c • X.val :=
  unitaryComplexificationMap_tmul _ c X

end ClassicalFPP.SectionSix
