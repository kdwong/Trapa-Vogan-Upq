import ClassicalFPP.SectionFourSymplecticPhaseLie
import ClassicalFPP.SectionFourSymplecticNeighbors

/-! Full symplectic Cartan coordinates in the original conjugate phase
convention, including the interchange of both original rational summands. -/

noncomputable section
open Matrix LieAlgebra WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]
local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "GL" => Matrix.GeneralLinearGroup I ℂ
local notation "sp" => LieAlgebra.Symplectic.sp I ℂ

/-- The contragredient automorphism of the compact complex matrix group. -/
def symplecticPhaseGeneralLinear : GL →* GL where
  toFun A :=
    { val := (A⁻¹).val.transpose
      inv := A.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one] }
  map_one' := by apply Units.ext; simp
  map_mul' A B := by
    apply Units.ext
    simp [_root_.mul_inv_rev, Matrix.transpose_mul]

theorem symplecticPhaseGeneralLinear_apply (A : GL) :
    (symplecticPhaseGeneralLinear A).val = (A⁻¹).val.transpose := rfl

theorem symplecticPhaseGeneralLinear_involutive :
    Function.Involutive (symplecticPhaseGeneralLinear (I := I)) := by
  intro A
  apply Units.ext
  exact Matrix.transpose_transpose A.val

theorem symplecticPhaseGeneralLinear_originalReal
    (g : Langlands.RealCoveringGroups.symplecticOrthogonalSubgroup I) :
    symplecticPhaseGeneralLinear
        (symplecticComplexCompactEquiv (symplecticRealCompactInclusion g)) =
      symplecticRealCompactConjugate g := by
  apply Units.ext
  rw [symplecticPhaseGeneralLinear_apply, symplecticRealCompact_coordinate_inverse,
    Matrix.transpose_transpose]

theorem symplecticPhaseGeneralLinear_Levi (A : GL) :
    symplecticLeviGroupMatrix (symplecticPhaseGeneralLinear A) =
      (symplecticLeviGroupMatrix A⁻¹).transpose := by
  simp [symplecticLeviGroupMatrix, symplecticPhaseGeneralLinear,
    Matrix.fromBlocks_transpose]

private def phaseJInvertible : Invertible (Matrix.J I ℂ) :=
  invertibleOfLeftInverse _ (-Matrix.J I ℂ) (by
    rw [Matrix.neg_mul, Matrix.J_squared, neg_neg])

private theorem phaseJ_preserves_form :
    (Matrix.J I ℂ).transpose * Matrix.J I ℂ * Matrix.J I ℂ = Matrix.J I ℂ := by
  rw [Matrix.J_transpose, Matrix.neg_mul, Matrix.J_squared, neg_neg, Matrix.one_mul]

/-- Conjugation by the standard symplectic matrix, on the transformed
ambient Lie algebra. Its matrix formula is negative transpose. -/
def symplecticPhaseLieEquiv : sp ≃ₗ⁅ℂ⁆ sp :=
  (skewAdjointMatricesLieSubalgebraEquiv (Matrix.J I ℂ) (Matrix.J I ℂ)
    phaseJInvertible).trans
      (LieEquiv.ofEq _ sp (by rw [phaseJ_preserves_form]; rfl))

theorem symplecticPhaseLieEquiv_apply (X : sp) :
    (symplecticPhaseLieEquiv X).val = -X.val.transpose := by
  change ((Matrix.J I ℂ).lieConj phaseJInvertible).symm X.val = _
  rw [Matrix.lieConj_symm_apply, Matrix.J_inv,
    symplecticNegativeTranspose_eq_J_conjugation]
  simp only [Matrix.neg_mul, Matrix.mul_neg]

theorem symplecticPhaseLieEquiv_involutive :
    Function.Involutive (symplecticPhaseLieEquiv (I := I)) := by
  intro X
  apply Subtype.ext
  rw [symplecticPhaseLieEquiv_apply, symplecticPhaseLieEquiv_apply]
  simp

theorem symplecticPhaseLieEquiv_noncompact (X : sp) :
    symplecticPhaseLieEquiv X ∈ symplecticNoncompactSpace I ↔
      X ∈ symplecticNoncompactSpace I := by
  have ht (A : M) : -A.transpose = 0 ↔ A = 0 := by
    constructor
    · intro h
      simpa using congrArg (fun B : M ↦ -B.transpose) h
    · intro h; simp [h]
  change ((symplecticPhaseLieEquiv X).val.toBlocks₁₁ = 0 ∧
    (symplecticPhaseLieEquiv X).val.toBlocks₂₂ = 0) ↔ _
  rw [symplecticPhaseLieEquiv_apply]
  change (-X.val.toBlocks₁₁.transpose = 0 ∧ -X.val.toBlocks₂₂.transpose = 0) ↔ _
  exact and_congr (ht _) (ht _)

theorem symplecticPhaseLieEquiv_Levi (A : M) :
    symplecticPhaseLieEquiv (symplecticLevi A) =
      symplecticLevi (symplecticPhaseMatrixLieEquiv A) := by
  apply Subtype.ext
  rw [symplecticPhaseLieEquiv_apply]
  simp [symplecticLevi, symplecticLeviMatrix, symplecticPhaseMatrixLieEquiv_apply,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

theorem symplecticPhaseLieEquiv_upper (B : symmetricMatrices I) :
    symplecticPhaseLieEquiv (symplecticUpper B) = symplecticLower (-B) := by
  apply Subtype.ext
  rw [symplecticPhaseLieEquiv_apply]
  simp [symplecticUpper, symplecticLower, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_neg]
  exact B.property

theorem symplecticPhaseLieEquiv_lower (B : symmetricMatrices I) :
    symplecticPhaseLieEquiv (symplecticLower B) = symplecticUpper (-B) := by
  apply Subtype.ext
  rw [symplecticPhaseLieEquiv_apply]
  simp [symplecticUpper, symplecticLower, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_neg]
  exact B.property

theorem symplecticPhaseLieEquiv_symm_upper (B : symmetricMatrices I) :
    symplecticPhaseLieEquiv.symm (symplecticUpper B) = symplecticLower (-B) := by
  apply symplecticPhaseLieEquiv.injective
  change symplecticPhaseLieEquiv (symplecticPhaseLieEquiv.symm (symplecticUpper B)) =
    symplecticPhaseLieEquiv (symplecticLower (-B))
  rw [symplecticPhaseLieEquiv.apply_symm_apply, symplecticPhaseLieEquiv_lower, neg_neg]

theorem symplecticPhaseLieEquiv_symm_lower (B : symmetricMatrices I) :
    symplecticPhaseLieEquiv.symm (symplecticLower B) = symplecticUpper (-B) := by
  apply symplecticPhaseLieEquiv.injective
  change symplecticPhaseLieEquiv (symplecticPhaseLieEquiv.symm (symplecticLower B)) =
    symplecticPhaseLieEquiv (symplecticUpper (-B))
  rw [symplecticPhaseLieEquiv.apply_symm_apply, symplecticPhaseLieEquiv_upper, neg_neg]

theorem symplecticPhase_matrix_conjugation (A : GL) (X : N) :
    -(symplecticLeviGroupMatrix A * X * symplecticLeviGroupMatrix A⁻¹).transpose =
      symplecticLeviGroupMatrix (symplecticPhaseGeneralLinear A) * (-X.transpose) *
        symplecticLeviGroupMatrix (symplecticPhaseGeneralLinear A)⁻¹ := by
  have hi : symplecticPhaseGeneralLinear A⁻¹ = (symplecticPhaseGeneralLinear A)⁻¹ :=
    map_inv (symplecticPhaseGeneralLinear (I := I)) A
  rw [symplecticPhaseGeneralLinear_Levi, ← hi,
    symplecticPhaseGeneralLinear_Levi, inv_inv]
  simp only [Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}

/-- Transport all original Cartan matrix coordinates, including their
rational adjoint identification, to the contragredient phase convention. -/
def SymplecticCartanMatrixCoordinates.phase (C : SymplecticCartanMatrixCoordinates P I) :
    SymplecticCartanMatrixCoordinates P I where
  lie := C.lie.trans symplecticPhaseLieEquiv
  noncompact_iff X := (C.noncompact_iff X).trans (symplecticPhaseLieEquiv_noncompact _).symm
  points := symplecticPhaseGeneralLinear.comp C.points
  adjoint k X := by
    change (symplecticPhaseLieEquiv (C.lie (atPoint k.ofConv P.adjoint X))).val =
      symplecticLeviGroupMatrix (symplecticPhaseGeneralLinear (C.points k)) *
        (symplecticPhaseLieEquiv (C.lie X)).val *
          symplecticLeviGroupMatrix (symplecticPhaseGeneralLinear (C.points k))⁻¹
    rw [symplecticPhaseLieEquiv_apply, symplecticPhaseLieEquiv_apply, C.adjoint]
    exact symplecticPhase_matrix_conjugation _ _

theorem SymplecticCartanMatrixCoordinates.phase_points
    (C : SymplecticCartanMatrixCoordinates P I) (k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) :
    (C.phase.points k).val = ((C.points k)⁻¹).val.transpose := rfl

theorem symplecticNativePhaseUpper (C : SymplecticCartanMatrixCoordinates P I)
    (D : CompactWeightData P) (B : symmetricMatrices I) :
    symplecticNativeUpper C.phase D B = -symplecticNativeLower C D B := by
  apply Subtype.ext
  change C.lie.symm (symplecticPhaseLieEquiv.symm (symplecticUpper B)) =
    -C.lie.symm (symplecticLower B)
  rw [symplecticPhaseLieEquiv_symm_upper, map_neg, map_neg]

theorem symplecticNativePhaseLower (C : SymplecticCartanMatrixCoordinates P I)
    (D : CompactWeightData P) (B : symmetricMatrices I) :
    symplecticNativeLower C.phase D B = -symplecticNativeUpper C D B := by
  apply Subtype.ext
  change C.lie.symm (symplecticPhaseLieEquiv.symm (symplecticLower B)) =
    -C.lie.symm (symplecticUpper B)
  rw [symplecticPhaseLieEquiv_symm_lower, map_neg, map_neg]

end ClassicalFPP.SectionFour
