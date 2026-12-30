import ClassicalFPP.SectionFourOriginalMatrixHighest
import ClassicalFPP.SectionFourMatrixOpposite

/-! The converse positive-root criterion in the original compact coordinates. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- Every strictly upper native compact matrix belongs to the original
positive-root subalgebra. -/
theorem originalNativeCompact_positive_of_strictUpper
    (Y : (originalSymplecticCartanPair n).k)
    (hY : ∀ i j : Fin n, j ≤ i → (originalNativeCompactLieEquiv n Y) i j = 0) :
    Y ∈ positiveRootSubalgebra (originalNativeCompactCartan n)
      (originalNativeCompactWeightData n).positiveElement := by
  let F := originalNativeCompactLieEquiv n
  let X : matrixUpperStrictLie n := ⟨F Y, (matrixUpperStrictLie_mem_iff n _).mpr hY⟩
  let L : matrixUpperStrictLie n →ₗ[ℂ] (originalSymplecticCartanPair n).k :=
    F.symm.toLinearMap.comp (matrixUpperStrictLie n).incl.toLinearMap
  have he : ∑ i : MatrixLowerIndex n, (matrixUpperStrictBasis n).repr X i • L (matrixUpperStrictBasis n i) = Y := by
    have h := congrArg L ((matrixUpperStrictBasis n).sum_repr X)
    simp only [map_sum, map_smul] at h
    exact h.trans (F.symm_apply_apply Y)
  rw [← he]
  apply (positiveRootSubalgebra (originalNativeCompactCartan n)
    (originalNativeCompactWeightData n).positiveElement).toSubmodule.sum_mem
  intro i _
  apply (positiveRootSubalgebra (originalNativeCompactCartan n)
    (originalNativeCompactWeightData n).positiveElement).toSubmodule.smul_mem
  change F.symm (matrixUpperStrictBasis n i : Matrix (Fin n) (Fin n) ℂ) ∈ _
  rw [matrixUpperStrictBasis_single]
  exact originalNativeMatrixUnit_mem_positive n i.val.2 i.val.1 i.property

end ClassicalFPP.SectionFour
