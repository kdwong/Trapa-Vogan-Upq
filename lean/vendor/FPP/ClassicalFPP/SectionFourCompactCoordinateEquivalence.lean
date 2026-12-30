import ClassicalFPP.SectionFourUniversalCompactBlock
import ClassicalFPP.SectionFourScalarCompactInverse
import ClassicalFPP.SectionFourCompactCoordinateEvaluation

/-! The full complex coordinate-algebra isomorphism for the compact
symplectic group, proved on the universal matrices. -/

noncomputable section
open Matrix TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "O" => coordinateHopfAlgebra ℂ r
local notation "Idx" => Fin r ⊕ Fin r

def generalLinearUniversalUnit : Matrix.GeneralLinearGroup (Fin r) O :=
  Matrix.GeneralLinearGroup.mk'' (genericMatrix ℂ r) (isUnit_det_genericMatrix ℂ r)

theorem generalLinearUniversalUnit_val :
    (generalLinearUniversalUnit r).val = genericMatrix ℂ r := rfl

def compactReverseRealHom : K →ₐ[ℝ] O :=
  compactCoordinateEval r (scalarCompactInverseMatrix (generalLinearUniversalUnit r))
    (scalarCompactInverseMatrix_symplectic _) (scalarCompactInverseMatrix_orthogonal _)

def compactReverseCoordinateHom : A →ₐ[ℂ] O :=
  AlgHom.liftEquiv ℝ ℂ K O (compactReverseRealHom r)

theorem compactReverseCoordinateHom_matrix :
    (compactComplexDefiningMatrix r).map (compactReverseCoordinateHom r) =
      scalarCompactInverseMatrix (generalLinearUniversalUnit r) := by
  ext i j
  change compactReverseCoordinateHom r
      ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r i j) = _
  rw [compactReverseCoordinateHom, AlgHom.liftEquiv_tmul, one_smul]
  exact congrArg (fun M : Matrix Idx Idx O ↦ M i j)
    (compactCoordinateEval_matrix r _
      (scalarCompactInverseMatrix_symplectic _)
      (scalarCompactInverseMatrix_orthogonal _))

theorem compactComplexCoordinate_ext
    {S : Type*} [CommRing S] [Algebra ℂ S]
    {f g : A →ₐ[ℂ] S}
    (h : (compactComplexDefiningMatrix r).map f =
      (compactComplexDefiningMatrix r).map g) : f = g := by
  apply Algebra.TensorProduct.ext_ring
  apply compactSymplecticCoordinate_ext r
  ext i j
  exact congrArg (fun M : Matrix Idx Idx S ↦ M i j) h

theorem compactReverseCoordinateHom_upperBlock :
    (compactUniversalGeneralLinear r).val.map (compactReverseCoordinateHom r) =
      genericMatrix ℂ r := by
  change ((compactUniversalCayleyMatrix r).map (compactReverseCoordinateHom r)).toBlocks₁₁ = _
  change ((scalarSymplecticCayley (compactComplexDefiningMatrix r)).map
    (compactReverseCoordinateHom r)).toBlocks₁₁ = _
  rw [scalarSymplecticCayley_map, compactReverseCoordinateHom_matrix,
    scalarCompactInverseMatrix_cayley]
  rfl

theorem compactReverse_comp_forward :
    (compactReverseCoordinateHom r).comp (compactGeneralLinearCoordinateHom r) =
      AlgHom.id ℂ O := by
  have hm : (genericMatrix ℂ r).map
      ((compactReverseCoordinateHom r).comp (compactGeneralLinearCoordinateHom r)) =
        genericMatrix ℂ r := by
    change ((genericMatrix ℂ r).map (compactGeneralLinearCoordinateHom r)).map
      (compactReverseCoordinateHom r) = _
    rw [compactGeneralLinearCoordinateHom_matrix, compactReverseCoordinateHom_upperBlock]
  apply coordinateHopfAlgebra_algHom_ext ℂ r
  intro i j
  simpa only [Matrix.map_apply, genericMatrix_apply, AlgHom.id_apply] using
    congrArg (fun M : Matrix (Fin r) (Fin r) O ↦ M i j) hm

theorem compactForward_comp_reverse :
    (compactGeneralLinearCoordinateHom r).comp (compactReverseCoordinateHom r) =
      AlgHom.id ℂ A := by
  let U := compactUniversalGeneralLinear r
  let V := generalLinearUniversalUnit r
  let θ := compactGeneralLinearCoordinateHom r
  have hval : V.val.map θ = U.val := compactGeneralLinearCoordinateHom_matrix r
  have h1 : (1 : Matrix (Fin r) (Fin r) O).map θ = 1 :=
    Matrix.map_one _ (map_zero θ) (map_one θ)
  have hi : U.val * (V⁻¹).val.map θ = 1 := by
    rw [← hval, ← Matrix.map_mul, V.mul_inv, h1]
  have hInv : (V⁻¹).val.map θ = (U⁻¹).val := by
    calc
      _ = (U⁻¹).val * (U.val * (V⁻¹).val.map θ) := by
        rw [← Matrix.mul_assoc, U.inv_mul, Matrix.one_mul]
      _ = _ := by rw [hi, Matrix.mul_one]
  apply compactComplexCoordinate_ext r
  change ((compactComplexDefiningMatrix r).map (compactReverseCoordinateHom r)).map θ =
    compactComplexDefiningMatrix r
  apply (scalarSymplecticCayley (I := Fin r) (S := A)).injective
  rw [← scalarSymplecticCayley_map, compactReverseCoordinateHom_matrix,
    scalarCompactInverseMatrix_cayley]
  have h0 : (0 : Matrix (Fin r) (Fin r) O).map θ = 0 := Matrix.map_zero _ (map_zero θ)
  rw [scalarSymplecticLeviMatrix, Matrix.fromBlocks_map, Matrix.transpose_map,
    hval, hInv, h0]
  exact (compactUniversalCayley_eq_blocks r).symm

/-- The coordinate algebra of the complexified compact symplectic group
is the complete general-linear coordinate algebra, including the inverse determinant. -/
def compactGeneralLinearCoordinateEquiv : O ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (compactGeneralLinearCoordinateHom r) (compactReverseCoordinateHom r)
    (compactForward_comp_reverse r) (compactReverse_comp_forward r)

end ClassicalFPP.SectionFour
