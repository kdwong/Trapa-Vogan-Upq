import ClassicalFPP.SectionFourLemma47DiagonalCoordinate
import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.SectionFourOriginalProductHighestWeight
import ClassicalFPP.SectionFourOriginalCompactTypes

/-! The original diagonal weight character in the native compact
highest-weight coordinates. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.GeneralLinear
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "I" => Fin n
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => DiagonalLaurentCoordinate I
local notation "P" => originalSymplecticCartanPair n
local notation "F" => originalNativeCompactLieEquiv n
local notation "E" => originalCompactTangentEquiv n
local notation "U" => compactUniversalGeneralLinear n
local notation "G" => genericMatrix ℂ n

theorem lemma47NativeCompactHopfEquiv_matrix :
    (G).map (lemma47NativeCompactHopfEquiv n) = ((U)⁻¹).val.transpose := by
  let f := (compactGeneralLinearHopfEquiv n).toAlgEquiv.toAlgHom
  have hU : Matrix.GeneralLinearGroup.map f.toRingHom (generalLinearUniversalUnit n) = U := by
    apply Units.ext
    exact compactGeneralLinearCoordinateHom_matrix n
  have h := compactContragredientUnit_map f.toRingHom (generalLinearUniversalUnit n)
  rw [hU] at h
  ext i j
  change f (generalLinearContragredientHopfEquiv n ((G) i j)) = _
  have he := congrArg (fun M : Matrix I I (coordinateHopfAlgebra ℂ n) ↦ M i j)
    (generalLinearContragredientCoordinateHom_matrix n)
  change generalLinearContragredientHopfEquiv n ((G) i j) =
    (compactContragredientUnit (generalLinearUniversalUnit n)).val i j at he
  rw [he]
  exact (congrArg (fun M : Matrix.GeneralLinearGroup I A ↦ M.val i j) h).symm

private theorem compactUniversal_counit :
    (U).val.map (Coalgebra.counit (R := ℂ)) = 1 := by
  rw [← compactGeneralLinearHopfEquiv_matrix]
  ext i j
  change Coalgebra.counit (R := ℂ) (compactGeneralLinearHopfEquiv n ((G) i j)) = _
  rw [CoalgHomClass.counit_comp_apply]
  exact congrArg (fun M : Matrix I I ℂ ↦ M i j) (map_counit_genericMatrix ℂ n)

private theorem compactInclusion_nativeMatrix (D : AlgebraicGroupLieAlgebra ℂ A) :
    (F) ((E).symm D) = -((U).val.map (tangentFunctional A D)).transpose := by
  let Z := (E).symm D
  have hz : (P).inclusion D = Z.val := by
    have h := originalCompactTangentEquiv_inclusion n Z
    rwa [LieEquiv.apply_symm_apply] at h
  have hm : (symplecticComplexification Z.val).val =
      (compactComplexDefiningMatrix n).map (tangentFunctional A D) := by
    rw [← hz]
    change (symplecticComplexification (symplecticComplexification.symm
      (compactDefiningSymplecticLieHom n D))).val = _
    rw [LieEquiv.apply_symm_apply]
    change compactDefiningMatrixLieHom n D = _
    rw [compactDefiningMatrixLieHom_apply]
    unfold rationalDefiningDifferentialMatrix
    rw [compactSymplecticDefiningRepresentation_coefficients]
    rfl
  have hn := congrArg (fun X : LieAlgebra.Symplectic.sp I ℂ ↦ X.val.toBlocks₁₁)
    (originalNativeCompactLieEquiv_coordinates n Z)
  change (symplecticPhaseLieEquiv (symplecticCayley (symplecticComplexification Z.val))).val.toBlocks₁₁ =
    (F) Z at hn
  rw [symplecticPhaseLieEquiv_apply, symplecticCayley_apply] at hn
  change (F) Z = -((scalarSymplecticCayley (compactComplexDefiningMatrix n)).map
    (tangentFunctional A D)).toBlocks₁₁.transpose
  rw [scalarSymplecticCayley_map_linear, ← hm]
  exact hn.symm

/-- The matrix of a compact tangent in the native phase is obtained by
applying its functional to the native defining coefficients. -/
theorem lemma47NativeCompactTangent_matrix (D : AlgebraicGroupLieAlgebra ℂ A) :
    ((G).map (lemma47NativeCompactHopfEquiv n)).map (tangentFunctional A D) =
      (F) ((E).symm D) := by
  rw [lemma47NativeCompactHopfEquiv_matrix, Matrix.transpose_map, tangent_matrix_unit_inverse D (U) (compactUniversal_counit n),
    compactInclusion_nativeMatrix]
  rfl

/-- The tangent dual to the $i$th Laurent exponent maps to the $i$th
diagonal matrix unit in the native compact Lie algebra. -/
theorem lemma47NativeDiagonalCoordinate_tangent (i : I) :
    (F) ((E).symm (coordinateTangentMap (lemma47NativeDiagonalCoordinate n) (diagonalLaurentTangent i))) =
      Matrix.single i i (1 : ℂ) := by
  rw [← lemma47NativeCompactTangent_matrix]
  have h : ((G).map (lemma47NativeCompactHopfEquiv n)).map
      (tangentFunctional A (coordinateTangentMap (lemma47NativeDiagonalCoordinate n) (diagonalLaurentTangent i))) =
      ((G).map (diagonalLaurentGLCoordinate n)).map (diagonalLaurentExponent i) := by
    ext j k
    change tangentFunctional A (coordinateTangentMap (lemma47NativeDiagonalCoordinate n) (diagonalLaurentTangent i))
        (lemma47NativeCompactHopfEquiv n ((G) j k)) = _
    rw [← diagonalLaurentTangent_functional i, coordinateTangentMap_functional]
    change tangentFunctional T (diagonalLaurentTangent i)
      (lemma47NativeDiagonalCoordinate n (lemma47NativeCompactHopfEquiv n ((G) j k))) = _
    rw [lemma47NativeDiagonalCoordinate_apply]
    rfl
  rw [h, diagonalLaurentGLCoordinate_matrix]
  ext j k
  by_cases he : j = k
  · subst k
    simp [diagonalLaurentMatrix, Matrix.single_apply, Pi.single_apply]
  · have hn : i = j → i ≠ k := fun h₁ h₂ ↦ he (h₁.symm.trans h₂)
    simpa [diagonalLaurentMatrix, Matrix.diagonal_apply_ne _ he, Matrix.single_apply] using hn

end ClassicalFPP.SectionFour
