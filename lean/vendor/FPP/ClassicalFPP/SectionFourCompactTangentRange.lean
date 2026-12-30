import ClassicalFPP.SectionFourCompactInfinitesimalMatrix
import ClassicalFPP.SectionFourDualNumberTangentLift
import ClassicalFPP.SectionFourCompactTangentFaithfulness

noncomputable section

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r
local notation "spC" => LieAlgebra.Symplectic.sp (Fin r) ℂ

/-- The actual dual-number point defined by a skew-transpose symplectic matrix. -/
def compactTangentMatrixPoint (H : spC) (hH : -H.val.transpose = H.val) :
    A →ₐ[ℂ] DualNumber ℂ :=
  compactComplexCoordinateEval r (compactInfinitesimalMatrix r H.val)
    (compactInfinitesimalMatrix_symplectic r H) (compactInfinitesimalMatrix_orthogonal r H.val hH)

theorem compactTangentMatrixPoint_matrix (H : spC) (hH : -H.val.transpose = H.val) :
    (compactComplexDefiningMatrix r).map (compactTangentMatrixPoint r H hH) =
      compactInfinitesimalMatrix r H.val :=
  compactComplexCoordinateEval_matrix r _ _ _

/-- The constant part of this original algebraic point is exactly the identity counit. -/
theorem compactTangentMatrixPoint_fst (H : spC) (hH : -H.val.transpose = H.val) (a : A) :
    (compactTangentMatrixPoint r H hH a).fst = Coalgebra.counit (R := ℂ) a := by
  have he : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (compactTangentMatrixPoint r H hH) =
      Bialgebra.counitAlgHom ℂ A := by
    apply compactComplexCoordinate_ext r
    change ((compactComplexDefiningMatrix r).map (compactTangentMatrixPoint r H hH)).map
      TrivSqZeroExt.fst = (compactComplexDefiningMatrix r).map (Bialgebra.counitAlgHom ℂ A)
    rw [compactTangentMatrixPoint_matrix, compactInfinitesimalMatrix_fst]
    apply Matrix.ext
    intro i j
    exact (compactComplexDefiningMatrix_counit r i j).symm
  exact AlgHom.congr_fun he a

/-- The identity tangent constructed from the original dual-number point. -/
def compactSkewSymplecticTangent (H : spC) (hH : -H.val.transpose = H.val) :
    AlgebraicGroupLieAlgebra ℂ A :=
  dualNumberIdentityTangent (compactTangentMatrixPoint r H hH) (compactTangentMatrixPoint_fst r H hH)

/-- Every skew-transpose symplectic matrix is recovered exactly by the
original defining differential, without a tangent-surjectivity assumption. -/
theorem compactSkewSymplecticTangent_differential (H : spC) (hH : -H.val.transpose = H.val) :
    compactDefiningSymplecticLieHom r (compactSkewSymplecticTangent r H hH) = H := by
  apply Subtype.ext
  change compactDefiningMatrixLieHom r (compactSkewSymplecticTangent r H hH) = H.val
  rw [compactDefiningMatrixLieHom_apply]
  change (rationalDefiningCoefficientMatrix (compactSymplecticDefiningRepresentation r)).map
      (tangentFunctional A (compactSkewSymplecticTangent r H hH)) = H.val
  rw [compactSymplecticDefiningRepresentation_coefficients]
  apply Matrix.ext
  intro i j
  change tangentFunctional A (dualNumberIdentityTangent (compactTangentMatrixPoint r H hH)
    (compactTangentMatrixPoint_fst r H hH)) (compactComplexDefiningMatrix r i j) = H.val i j
  rw [tangentFunctional_dualNumberIdentityTangent]
  exact congrArg (fun M : Matrix Idx Idx (DualNumber ℂ) ↦ (M i j).snd)
    (compactTangentMatrixPoint_matrix r H hH)

/-- The full image of the actual defining tangent map is precisely the
skew-transpose symplectic subalgebra, in every rank. -/
theorem compactDefiningSymplecticLieHom_mem_range_iff (H : spC) :
    H ∈ (compactDefiningSymplecticLieHom r).range ↔ -H.val.transpose = H.val := by
  constructor
  · rintro ⟨Z, rfl⟩
    exact compactDefiningSymplecticLieHom_fixed r Z
  · intro hH
    exact ⟨compactSkewSymplecticTangent r H hH, compactSkewSymplecticTangent_differential r H hH⟩

end ClassicalFPP.SectionFour
