import ClassicalFPP.SectionFourCompactLeviComplexification
import ClassicalFPP.SectionFourScalarCompactLevi

noncomputable section
open Matrix ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ) (c : Fin r → ℝ)
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "B" => ℂ ⊗[ℝ] L
local notation "Idx" => Fin r ⊕ Fin r

theorem compactLeviComplexDefiningMatrix_commute_signedForm :
    Commute (compactLeviComplexDefiningMatrix r c)
      ((doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ B)) := by
  let f : L →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have h := congrArg (fun M : Matrix Idx Idx L ↦ M.map f)
    (compactLeviGenericMatrix_commute_signedForm r c).eq
  have hD : ((doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ L)).map f =
      (doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ B) := by
    ext i j
    exact f.commutes (doubledRealForm (Matrix.diagonal c) i j)
  rw [Matrix.map_mul, Matrix.map_mul, hD] at h
  exact h

/-- The defining general-linear block preserves every original signed
compact level, including the zero level. -/
theorem compactLeviUniversalGeneralLinear_commute_diagonal :
    Commute (compactLeviUniversalGeneralLinear r c).val
      (Matrix.diagonal (fun i ↦ algebraMap ℝ B (c i))) := by
  let D : Matrix (Fin r) (Fin r) B := Matrix.diagonal (fun i ↦ algebraMap ℝ B (c i))
  have hD : (doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ B) =
      Matrix.fromBlocks D 0 0 D := by
    simp only [doubledRealForm, Matrix.fromBlocks_map,
      Matrix.diagonal_map (map_zero (algebraMap ℝ B)),
      Matrix.map_zero _ (map_zero (algebraMap ℝ B)), D]
  have h := compactLeviComplexDefiningMatrix_commute_signedForm r c
  rw [hD] at h
  rw [compactLeviUniversalGeneralLinear_matrix]
  exact compactUpperBlock_commute_of_doubled _ D
    ((scalarSymplecticCayley_commute_doubled_iff _ D).mpr h)

/-- Distinct original signed levels have zero off-diagonal defining
coefficients in the full coordinate algebra, not only at real points. -/
theorem compactLeviUniversalGeneralLinear_entry_eq_zero (i j : Fin r) (hij : c i ≠ c j) :
    (compactLeviUniversalGeneralLinear r c).val i j = 0 := by
  let U := (compactLeviUniversalGeneralLinear r c).val
  have h := congrArg (fun M : Matrix (Fin r) (Fin r) B ↦ M i j)
    (compactLeviUniversalGeneralLinear_commute_diagonal r c).eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hz : (algebraMap ℝ B) (c j - c i) * U i j = 0 := by
    rw [map_sub, sub_mul]
    exact sub_eq_zero.mpr ((mul_comm _ _).trans h)
  have hu : IsUnit ((algebraMap ℝ B) (c j - c i)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij.symm)).map (algebraMap ℝ B)
  exact (hu.mul_right_eq_zero).mp hz

theorem compactLeviGeneralLinearRestriction_entry_eq_zero (i j : Fin r) (hij : c i ≠ c j) :
    compactLeviGeneralLinearRestriction r c (TauCeti.GeneralLinear.genericMatrix ℂ r i j) = 0 := by
  have h := congrArg (fun M : Matrix (Fin r) (Fin r) B ↦ M i j)
    (compactLeviGeneralLinearRestriction_matrix r c)
  exact h.trans (compactLeviUniversalGeneralLinear_entry_eq_zero r c i j hij)

end ClassicalFPP.SectionFour
