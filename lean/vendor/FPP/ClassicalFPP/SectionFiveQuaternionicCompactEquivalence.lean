import ClassicalFPP.SectionFiveQuaternionicCompactDefining
import ClassicalFPP.SectionFiveQuaternionicCompactInverse
import ClassicalFPP.SectionFiveQuaternionicCompactEvaluation

/-! The full complex coordinate Hopf isomorphism for the compact quaternionic factor. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix CategoryTheory Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "n" => r + r
local notation "K" => quaternionicCompactCoordinateAlgebra r
local notation "B" => ℂ ⊗[ℝ] K
local notation "O" => symplecticCoordinateAlgebra ℂ r
local notation "Idx" => Fin n ⊕ Fin n

private def quaternionicGeneralLinearMorphism : coordinateHopfAlgebra ℂ n ⟶ CommHopfAlgCat.of ℂ B :=
  CommHopfAlgCat.ofHom (quaternionicCompactGeneralLinearRestriction r)

private theorem quaternionicForward_condition :
    let Y := (genericMatrix ℂ n).map (quaternionicGeneralLinearMorphism r).hom.toAlgHom
    let J := (symplecticFormMatrix ℂ r).map (algebraMap ℂ B)
    Y * J * Y.transpose = J := by
  change (genericMatrix ℂ n).map (quaternionicCompactGeneralLinearRestriction r).toAlgHom *
    (symplecticFormMatrix ℂ r).map (algebraMap ℂ B) *
    ((genericMatrix ℂ n).map (quaternionicCompactGeneralLinearRestriction r).toAlgHom).transpose = _
  rw [quaternionicCompactGeneralLinearRestriction_matrix]
  exact (toSymplecticBlocks_mem_iff ℂ r _).mp (quaternionicCompactUniversal_symplectic r)

def quaternionicCompactSymplecticRestriction : O →ₐc[ℂ] B :=
  (bilinearStabilizerLift (symplecticFormMatrix ℂ r)
    (quaternionicGeneralLinearMorphism r) (quaternionicForward_condition r)).hom

theorem quaternionicCompactSymplecticRestriction_matrix :
    (bilinearStabilizerGenericMatrix (symplecticFormMatrix ℂ r)).map
      (quaternionicCompactSymplecticRestriction r).toAlgHom = (quaternionicCompactUniversal r).val :=
  (map_bilinearStabilizerGenericMatrix_lift (symplecticFormMatrix ℂ r)
    (quaternionicGeneralLinearMorphism r) (quaternionicForward_condition r)).trans
      (quaternionicCompactGeneralLinearRestriction_matrix r)

def quaternionicSymplecticUniversal : Matrix.GeneralLinearGroup (Fin n) O :=
  Matrix.GeneralLinearGroup.mk'' (bilinearStabilizerGenericMatrix (symplecticFormMatrix ℂ r))
    (isUnit_det_bilinearStabilizerGenericMatrix (symplecticFormMatrix ℂ r))

theorem quaternionicSymplecticUniversal_mem :
    toSymplecticBlocks r O (quaternionicSymplecticUniversal r).val ∈ Matrix.symplecticGroup (Fin r) O :=
  symplecticGenericBlockMatrix_mem ℂ r

def quaternionicCompactReverseRealHom : K →ₐ[ℝ] O :=
  quaternionicCompactEval r (scalarCompactInverseMatrix (quaternionicSymplecticUniversal r))
    (scalarCompactInverseMatrix_symplectic _) (scalarCompactInverseMatrix_orthogonal _)
    (symplectic_inverse_compact_extra r _ (quaternionicSymplecticUniversal_mem r))

def quaternionicCompactReverseHom : B →ₐ[ℂ] O :=
  AlgHom.liftEquiv ℝ ℂ K O (quaternionicCompactReverseRealHom r)

theorem quaternionicCompactReverseHom_matrix :
    (quaternionicCompactComplexMatrix r).map (quaternionicCompactReverseHom r) =
      scalarCompactInverseMatrix (quaternionicSymplecticUniversal r) := by
  ext i j
  change quaternionicCompactReverseHom r ((1 : ℂ) ⊗ₜ[ℝ] quaternionicCompactGenericMatrix r i j) = _
  rw [quaternionicCompactReverseHom, AlgHom.liftEquiv_tmul, one_smul]
  exact congrArg (fun M : Matrix Idx Idx O ↦ M i j)
    (quaternionicCompactEval_matrix r _ (scalarCompactInverseMatrix_symplectic _)
      (scalarCompactInverseMatrix_orthogonal _)
      (symplectic_inverse_compact_extra r _ (quaternionicSymplecticUniversal_mem r)))

theorem quaternionicCompactReverseHom_upper :
    (quaternionicCompactUniversal r).val.map (quaternionicCompactReverseHom r) =
      (quaternionicSymplecticUniversal r).val := by
  have he : (quaternionicCompactUniversal r).val.map (quaternionicCompactReverseHom r) =
      ((scalarSymplecticCayley (quaternionicCompactComplexMatrix r)).map
        (quaternionicCompactReverseHom r)).toBlocks₁₁ := by
    rw [quaternionicCompactComplexMatrix_inverse, scalarCompactInverseMatrix_cayley]
    rfl
  rw [he, scalarSymplecticCayley_map, quaternionicCompactReverseHom_matrix,
    scalarCompactInverseMatrix_cayley]
  rfl

theorem quaternionicCompactComplexCoordinate_ext {S : Type*} [CommRing S] [Algebra ℂ S]
    {f g : B →ₐ[ℂ] S}
    (h : (quaternionicCompactComplexMatrix r).map f = (quaternionicCompactComplexMatrix r).map g) : f = g := by
  apply Algebra.TensorProduct.ext_ring
  apply quaternionicCompactCoordinate_ext r
  ext i j
  exact congrArg (fun M : Matrix Idx Idx S ↦ M i j) h

theorem quaternionicCompactReverse_comp_forward :
    (quaternionicCompactReverseHom r).comp (quaternionicCompactSymplecticRestriction r).toAlgHom =
      AlgHom.id ℂ O := by
  apply bilinearStabilizerCoordinate_ext O (symplecticFormMatrix ℂ r)
  change ((bilinearStabilizerGenericMatrix (symplecticFormMatrix ℂ r)).map
    (quaternionicCompactSymplecticRestriction r).toAlgHom).map (quaternionicCompactReverseHom r) = _
  rw [quaternionicCompactSymplecticRestriction_matrix, quaternionicCompactReverseHom_upper]
  rfl

theorem quaternionicCompactForward_comp_reverse :
    (quaternionicCompactSymplecticRestriction r).toAlgHom.comp (quaternionicCompactReverseHom r) =
      AlgHom.id ℂ B := by
  let φ := (quaternionicCompactSymplecticRestriction r).toAlgHom
  let U := quaternionicCompactUniversal r
  let V := quaternionicSymplecticUniversal r
  have hv : V.val.map φ = U.val := quaternionicCompactSymplecticRestriction_matrix r
  have h1 : (1 : Matrix (Fin n) (Fin n) O).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)
  have hi : U.val * (V⁻¹).val.map φ = 1 := by
    rw [← hv, ← Matrix.map_mul, V.mul_inv, h1]
  have hinv : (V⁻¹).val.map φ = (U⁻¹).val := by
    calc
      _ = (U⁻¹).val * (U.val * (V⁻¹).val.map φ) := by rw [← Matrix.mul_assoc, U.inv_mul, Matrix.one_mul]
      _ = _ := by rw [hi, Matrix.mul_one]
  apply quaternionicCompactComplexCoordinate_ext r
  rw [AlgHom.coe_comp, ← Matrix.map_map]
  simp only [AlgHom.coe_id, Matrix.map_id]
  rw [quaternionicCompactReverseHom_matrix]
  apply (scalarSymplecticCayley (I := Fin n) (S := B)).injective
  rw [← scalarSymplecticCayley_map, scalarCompactInverseMatrix_cayley,
    quaternionicCompactComplexMatrix_inverse, scalarCompactInverseMatrix_cayley]
  have h0 : (0 : Matrix (Fin n) (Fin n) O).map φ = 0 := Matrix.map_zero _ (map_zero φ)
  rw [scalarSymplecticLeviMatrix, Matrix.fromBlocks_map, Matrix.transpose_map, hv, hinv, h0]
  rfl

def quaternionicCompactSymplecticHopfEquiv : O ≃ₐc[ℂ] B where
  __ := quaternionicCompactSymplecticRestriction r
  toFun := quaternionicCompactSymplecticRestriction r
  invFun := quaternionicCompactReverseHom r
  left_inv x := AlgHom.congr_fun (quaternionicCompactReverse_comp_forward r) x
  right_inv x := AlgHom.congr_fun (quaternionicCompactForward_comp_reverse r) x

end ClassicalFPP.SectionFive
