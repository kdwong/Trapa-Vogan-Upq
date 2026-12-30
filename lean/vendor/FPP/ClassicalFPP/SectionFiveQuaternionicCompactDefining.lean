import ClassicalFPP.SectionFiveQuaternionicCompactAlgebra
import ClassicalFPP.SectionFiveQuaternionicCompactForm
import ClassicalFPP.SectionFourCompactHopfEquivalence
import ClassicalFPP.SectionSixCompactUnitaryDefining

/-! The rational defining symplectic representation of the compact quaternionic coordinate group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix TauCeti.Comodule Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "n" => r + r
local notation "K" => quaternionicCompactCoordinateAlgebra r
local notation "B" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin n ⊕ Fin n

def quaternionicCompactComplexRestriction :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] B :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) (quaternionicCompactRestriction r).hom

def quaternionicCompactUniversal : Matrix.GeneralLinearGroup (Fin n) B :=
  Matrix.GeneralLinearGroup.map (quaternionicCompactComplexRestriction r).toAlgHom.toRingHom
    (compactUniversalGeneralLinear n)

def quaternionicCompactComplexMatrix : Matrix Idx Idx B :=
  (compactComplexDefiningMatrix n).map (quaternionicCompactComplexRestriction r).toAlgHom

theorem quaternionicCompactComplexMatrix_extra :
    quaternionicCompactComplexMatrix r *
      Matrix.fromBlocks ((symplecticFormMatrix ℝ r).map (algebraMap ℝ B)) 0 0
        (-((symplecticFormMatrix ℝ r).map (algebraMap ℝ B))) *
      (quaternionicCompactComplexMatrix r).transpose =
      Matrix.fromBlocks ((symplecticFormMatrix ℝ r).map (algebraMap ℝ B)) 0 0
        (-((symplecticFormMatrix ℝ r).map (algebraMap ℝ B))) := by
  let E := toSymplecticBlocks n K
  have ht : E (quaternionicCompactGenericFullMatrix r).transpose =
      (E (quaternionicCompactGenericFullMatrix r)).transpose :=
    (Matrix.transpose_reindex _ _ _).symm
  have h := congrArg E (quaternionicCompactGenericFullMatrix_extra r)
  rw [map_mul, map_mul, ht, quaternionicCompactGenericMatrix_blocks, quaternionicCompactExtraForm_blocks] at h
  let f : K →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have hM : (quaternionicCompactGenericMatrix r).map f = quaternionicCompactComplexMatrix r := by
    ext i j
    rfl
  have hF : ((symplecticFormMatrix ℝ r).map (algebraMap ℝ K)).map f =
      (symplecticFormMatrix ℝ r).map (algebraMap ℝ B) := by
    ext i j
    exact f.commutes _
  have hc := congrArg (fun M : Matrix Idx Idx K ↦ M.map f) h
  simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero f), Matrix.map_neg _ (map_neg f), hM, hF] using hc

theorem quaternionicCompactComplexMatrix_inverse :
    quaternionicCompactComplexMatrix r = scalarCompactInverseMatrix (quaternionicCompactUniversal r) := by
  apply (scalarSymplecticCayley (I := Fin n) (S := B)).injective
  rw [quaternionicCompactComplexMatrix, ← scalarSymplecticCayley_map,
    scalarCompactInverseMatrix_cayley]
  change (compactUniversalCayleyMatrix n).map (quaternionicCompactComplexRestriction r).toAlgHom = _
  rw [compactUniversalCayley_eq_blocks, Matrix.fromBlocks_map, Matrix.transpose_map]
  simp only [Matrix.map_zero _ (map_zero (quaternionicCompactComplexRestriction r).toAlgHom)]
  rfl

theorem quaternionicCompactUniversal_symplectic :
    toSymplecticBlocks r B (quaternionicCompactUniversal r).val ∈ Matrix.symplecticGroup (Fin r) B := by
  apply (toSymplecticBlocks_mem_iff ℝ r _).mpr
  apply unitary_upper_preserves_quaternionic_form (quaternionicCompactUniversal r)
  rw [← quaternionicCompactComplexMatrix_inverse]
  exact quaternionicCompactComplexMatrix_extra r

def quaternionicCompactGeneralLinearRestriction : coordinateHopfAlgebra ℂ n →ₐc[ℂ] B :=
  (quaternionicCompactComplexRestriction r).comp (compactGeneralLinearHopfEquiv n).toBialgHom

theorem quaternionicCompactGeneralLinearRestriction_matrix :
    (genericMatrix ℂ n).map (quaternionicCompactGeneralLinearRestriction r).toAlgHom =
      (quaternionicCompactUniversal r).val := by
  change ((genericMatrix ℂ n).map (compactGeneralLinearCoordinateHom n)).map
    (quaternionicCompactComplexRestriction r).toAlgHom = _
  rw [compactGeneralLinearCoordinateHom_matrix]
  rfl

def quaternionicCompactDefiningRepresentation : RationalRepresentation K (Fin n → ℂ) :=
  definingMatrixComodule
    ((genericMatrix ℂ n).map (quaternionicCompactGeneralLinearRestriction r).toAlgHom)
    (generalLinear_coefficient_comul (quaternionicCompactGeneralLinearRestriction r))
    (generalLinear_coefficient_counit (quaternionicCompactGeneralLinearRestriction r))

theorem quaternionicCompactDefiningRepresentation_coefficients :
    rationalDefiningCoefficientMatrix (quaternionicCompactDefiningRepresentation r) =
      (quaternionicCompactUniversal r).val :=
  (definingMatrixComodule_coefficients _ _ _).trans (quaternionicCompactGeneralLinearRestriction_matrix r)

theorem quaternionicCompactDefiningRepresentation_point (f : B →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint f (quaternionicCompactDefiningRepresentation r)) =
      (quaternionicCompactUniversal r).val.map f := by
  have h := rationalDefiningPointMatrix_eq (quaternionicCompactDefiningRepresentation r) (WithConv.toConv f)
  rw [quaternionicCompactDefiningRepresentation_coefficients] at h
  exact h

end ClassicalFPP.SectionFive
