import ClassicalFPP.SectionFiveQuaternionicCompactDifferential
import ClassicalFPP.SectionFourCompactInfinitesimalMatrix
import ClassicalFPP.SectionFourDualNumberTangentLift

/-! The full symplectic image of the original rational compact tangent action. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "n" => r + r
local notation "K" => quaternionicCompactCoordinateAlgebra r
local notation "B" => ℂ ⊗[ℝ] K
local notation "spC" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "Idx" => Fin r ⊕ Fin r
local notation "E" => toSymplecticBlocks r ℂ
local notation "ED" => toSymplecticBlocks r (DualNumber ℂ)

def quaternionicCompactSymplecticTangentPoint (X : spC) : B →ₐ[ℂ] DualNumber ℂ :=
  (symplecticEval ℂ r (compactInfinitesimalMatrix r X.val)
    (compactInfinitesimalMatrix_symplectic r X)).comp (quaternionicCompactReverseHom r)

theorem quaternionicCompactSymplecticTangentPoint_matrix (X : spC) :
    ED ((quaternionicCompactUniversal r).val.map (quaternionicCompactSymplecticTangentPoint r X)) =
      compactInfinitesimalMatrix r X.val := by
  rw [quaternionicCompactSymplecticTangentPoint, AlgHom.coe_comp, ← Matrix.map_map,
    quaternionicCompactReverseHom_upper, ← toSymplecticBlocks_map]
  exact symplecticGenericBlockMatrix_map_eval ℂ r _ _

theorem quaternionicCompactSymplecticTangentPoint_fst (X : spC) (a : B) :
    (quaternionicCompactSymplecticTangentPoint r X a).fst = Coalgebra.counit (R := ℂ) a := by
  have hc := rationalDefiningCoefficientMatrix_counit (quaternionicCompactDefiningRepresentation r)
  rw [quaternionicCompactDefiningRepresentation_coefficients] at hc
  have hf : ((quaternionicCompactUniversal r).val.map
      (quaternionicCompactSymplecticTangentPoint r X)).map TrivSqZeroExt.fst = 1 := by
    apply (E).injective
    rw [← toSymplecticBlocks_map, quaternionicCompactSymplecticTangentPoint_matrix,
      compactInfinitesimalMatrix_fst, map_one]
  have he : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (quaternionicCompactSymplecticTangentPoint r X) =
      Bialgebra.counitAlgHom ℂ B := by
    apply quaternionicCompactUpperCoordinate_ext r
    rw [AlgHom.coe_comp, ← Matrix.map_map]
    exact hf.trans hc.symm
  exact AlgHom.congr_fun he a

def quaternionicCompactSymplecticTangent (X : spC) : AlgebraicGroupLieAlgebra ℂ B :=
  dualNumberIdentityTangent (quaternionicCompactSymplecticTangentPoint r X)
    (quaternionicCompactSymplecticTangentPoint_fst r X)

theorem quaternionicCompactSymplecticTangent_differential (X : spC) :
    quaternionicCompactDefiningSymplecticLieHom r (quaternionicCompactSymplecticTangent r X) = X := by
  apply Subtype.ext
  change quaternionicCompactDefiningMatrixLieHom r (quaternionicCompactSymplecticTangent r X) = X.val
  rw [quaternionicCompactDefiningMatrixLieHom_apply]
  calc
    _ = (ED ((quaternionicCompactUniversal r).val.map
        (quaternionicCompactSymplecticTangentPoint r X))).map TrivSqZeroExt.snd := by
      apply Matrix.ext
      intro i j
      exact tangentFunctional_dualNumberIdentityTangent
        (quaternionicCompactSymplecticTangentPoint r X)
        (quaternionicCompactSymplecticTangentPoint_fst r X) _
    _ = X.val := by rw [quaternionicCompactSymplecticTangentPoint_matrix, compactInfinitesimalMatrix_snd]

theorem quaternionicCompactDefiningSymplecticLieHom_surjective :
    Function.Surjective (quaternionicCompactDefiningSymplecticLieHom r) :=
  fun X ↦ ⟨quaternionicCompactSymplecticTangent r X, quaternionicCompactSymplecticTangent_differential r X⟩

def quaternionicCompactDefiningLieEquiv : AlgebraicGroupLieAlgebra ℂ B ≃ₗ⁅ℂ⁆ spC :=
  LieEquiv.ofBijective (quaternionicCompactDefiningSymplecticLieHom r)
    ⟨quaternionicCompactDefiningSymplecticLieHom_injective r,
      quaternionicCompactDefiningSymplecticLieHom_surjective r⟩

end ClassicalFPP.SectionFive
