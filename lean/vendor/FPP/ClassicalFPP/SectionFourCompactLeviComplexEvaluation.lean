import ClassicalFPP.SectionFourCompactLeviBlockCoordinates
import ClassicalFPP.SectionFourCompactLeviEvaluation

noncomputable section
open Matrix ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ) (c : Fin r → ℝ) {S : Type} [CommRing S] [Algebra ℂ S]
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "B" => ℂ ⊗[ℝ] L
local notation "Idx" => Fin r ⊕ Fin r

theorem compactLeviComplexCoordinate_ext
    {f g : B →ₐ[ℂ] S}
    (h : (compactLeviComplexDefiningMatrix r c).map f =
      (compactLeviComplexDefiningMatrix r c).map g) : f = g := by
  apply Algebra.TensorProduct.ext_ring
  apply compactLeviCoordinate_ext r c
  ext i j
  exact congrArg (fun M : Matrix Idx Idx S ↦ M i j) h

private theorem scalarCompactInverse_commute_diagonal
    (g : Matrix.GeneralLinearGroup (Fin r) S)
    (hg : Commute g.val (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i)))) :
    Commute (scalarCompactInverseMatrix g)
      ((doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ S)) := by
  let D : Matrix (Fin r) (Fin r) S := Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i))
  have hD : (doubledRealForm (Matrix.diagonal c)).map (algebraMap ℝ S) =
      Matrix.fromBlocks D 0 0 D := by
    simp only [doubledRealForm, Matrix.fromBlocks_map,
      Matrix.diagonal_map (map_zero (algebraMap ℝ S)),
      Matrix.map_zero _ (map_zero (algebraMap ℝ S)), D]
  have hi : Commute (g⁻¹).val D := hg.units_inv_left
  have hgD : Commute g.val D := hg
  have hDt : D.transpose = D := Matrix.diagonal_transpose _
  have hit : Commute (g⁻¹).val.transpose D := by
    have ht := congrArg Matrix.transpose hi.eq
    change (g⁻¹).val.transpose * D = D * (g⁻¹).val.transpose
    simpa only [Matrix.transpose_mul, hDt] using ht.symm
  rw [hD, ← scalarSymplecticCayley_commute_doubled_iff,
    scalarCompactInverseMatrix_cayley]
  change Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose * Matrix.fromBlocks D 0 0 D =
    Matrix.fromBlocks D 0 0 D * Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, hgD.eq, hit.eq]

theorem scalarCompactInverse_commute_rotation
    (g : Matrix.GeneralLinearGroup (Fin r) S)
    (hg : Commute g.val (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i)))) :
    Commute (scalarCompactInverseMatrix g) ((weightedRotation c).map (algebraMap ℝ S)) := by
  rw [← compactLeviRotation_eq_J_form r c]
  exact (compact_symplectic_commute_J _ (scalarCompactInverseMatrix_symplectic g)
    (scalarCompactInverseMatrix_orthogonal g)).mul_right
      (scalarCompactInverse_commute_diagonal r c g hg)

/-- Every invertible block preserving the original signed levels gives a
point of the complexification of the original real compact Levi. -/
def compactLeviComplexCoordinateEval (g : Matrix.GeneralLinearGroup (Fin r) S)
    (hg : Commute g.val (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i)))) : B →ₐ[ℂ] S :=
  AlgHom.liftEquiv ℝ ℂ L S
    (compactLeviCoordinateEval r c (scalarCompactInverseMatrix g)
      (scalarCompactInverseMatrix_symplectic g) (scalarCompactInverseMatrix_orthogonal g)
      (scalarCompactInverse_commute_rotation r c g hg))

theorem compactLeviComplexCoordinateEval_matrix (g : Matrix.GeneralLinearGroup (Fin r) S)
    (hg : Commute g.val (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i)))) :
    (compactLeviComplexDefiningMatrix r c).map (compactLeviComplexCoordinateEval r c g hg) =
      scalarCompactInverseMatrix g := by
  ext i j
  change compactLeviComplexCoordinateEval r c g hg
    ((1 : ℂ) ⊗ₜ[ℝ] compactLeviGenericMatrix r c i j) = _
  rw [compactLeviComplexCoordinateEval, AlgHom.liftEquiv_tmul, one_smul]
  exact congrArg (fun M : Matrix Idx Idx S ↦ M i j)
    (compactLeviCoordinateEval_matrix r c (scalarCompactInverseMatrix g)
      (scalarCompactInverseMatrix_symplectic g) (scalarCompactInverseMatrix_orthogonal g)
      (scalarCompactInverse_commute_rotation r c g hg))

theorem compactLeviComplexCoordinateEval_upperBlock (g : Matrix.GeneralLinearGroup (Fin r) S)
    (hg : Commute g.val (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i)))) :
    (compactLeviUniversalGeneralLinear r c).val.map (compactLeviComplexCoordinateEval r c g hg) =
      g.val := by
  rw [compactLeviUniversalGeneralLinear_matrix]
  change ((scalarSymplecticCayley (compactLeviComplexDefiningMatrix r c)).map
    (compactLeviComplexCoordinateEval r c g hg)).toBlocks₁₁ = _
  rw [scalarSymplecticCayley_map, compactLeviComplexCoordinateEval_matrix,
    scalarCompactInverseMatrix_cayley]
  rfl

end ClassicalFPP.SectionFour
