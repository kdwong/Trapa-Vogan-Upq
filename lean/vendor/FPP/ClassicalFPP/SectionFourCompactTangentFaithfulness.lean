import ClassicalFPP.SectionFourCompactAdjointDifferential
import ClassicalFPP.SectionFourTangentDualNumbers

/-! Faithfulness of the actual defining differential and compact tangent inclusion. -/

noncomputable section
open Matrix
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r

theorem compactDefiningMatrixLieHom_injective :
    Function.Injective (compactDefiningMatrixLieHom r) := by
  intro Z W hZW
  have hH := hZW
  rw [compactDefiningMatrixLieHom_apply, compactDefiningMatrixLieHom_apply] at hH
  have hm : (compactComplexDefiningMatrix r).map (tangentDualNumberPoint Z) =
      (compactComplexDefiningMatrix r).map (tangentDualNumberPoint W) := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · rfl
    · change tangentFunctional A Z (compactComplexDefiningMatrix r i j) =
        tangentFunctional A W (compactComplexDefiningMatrix r i j)
      have h := congrArg (fun M : Matrix Idx Idx ℂ ↦ M i j) hH
      change tangentFunctional A Z
          (rationalDefiningCoefficientMatrix (compactSymplecticDefiningRepresentation r) i j) =
        tangentFunctional A W
          (rationalDefiningCoefficientMatrix (compactSymplecticDefiningRepresentation r) i j) at h
      rwa [compactSymplecticDefiningRepresentation_coefficients] at h
  have hf := compactComplexCoordinate_ext r hm
  apply algebraicTangent_ext
  intro b
  exact congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hf b)

theorem compactOriginalTangentInclusion_injective :
    Function.Injective (compactOriginalTangentInclusion r) := by
  intro Z W hZW
  apply compactDefiningMatrixLieHom_injective r
  let e := symplecticComplexification (I := Fin r)
  have h := congrArg e hZW
  change e (e.symm (compactDefiningSymplecticLieHom r Z)) =
    e (e.symm (compactDefiningSymplecticLieHom r W)) at h
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  exact congrArg Subtype.val h

end ClassicalFPP.SectionFour
