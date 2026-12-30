import ClassicalFPP.SectionFourOriginalCompactRealConjugation
import ClassicalFPP.SectionFourSymplecticDefiningPoints
import ClassicalFPP.SectionFourSymplecticPhaseCoordinates

noncomputable section
open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ

private local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp

/-- The full Cartan matrix coordinates are constructed on the original pair,
using its actual compact defining points and actual rational adjoint action. -/
def originalSymplecticMatrixCoordinates :
    SymplecticCartanMatrixCoordinates (originalSymplecticCartanPair r) (Fin r) :=
  concreteSymplecticCartanCoordinatesOfDefiningPoints (originalSymplecticCartanPair r)
    (fun _ ↦ rfl) (compactSymplecticDefiningPoints r) (by
      intro k Y
      have h := compactOriginalAdjoint_atPoint r k Y
      have hi := congrArg (fun v : symplecticComplexCompact (I := Fin r) ↦ v.val.val)
        (map_inv (compactSymplecticDefiningPoints r) k)
      rw [hi] at h
      exact h)

/-- The original pair in the native contragredient compact phase convention. -/
def originalNativeSymplecticMatrixCoordinates :
    SymplecticCartanMatrixCoordinates (originalSymplecticCartanPair r) (Fin r) :=
  (originalSymplecticMatrixCoordinates r).phase

theorem originalNativeSymplecticMatrixCoordinates_points
    (k : WithConv ((ℂ ⊗[ℝ] K) →ₐ[ℂ] ℂ)) :
    ((originalNativeSymplecticMatrixCoordinates r).points k).val =
      (((originalSymplecticMatrixCoordinates r).points k)⁻¹).val.transpose :=
  SymplecticCartanMatrixCoordinates.phase_points (originalSymplecticMatrixCoordinates r) k

theorem originalNativeSymplecticMatrixCoordinates_upper
    (D : CompactWeightData (originalSymplecticCartanPair r))
    (B : symmetricMatrices (Fin r)) :
    symplecticNativeUpper (originalNativeSymplecticMatrixCoordinates r) D B =
      -symplecticNativeLower (originalSymplecticMatrixCoordinates r) D B :=
  symplecticNativePhaseUpper (originalSymplecticMatrixCoordinates r) D B

theorem originalNativeSymplecticMatrixCoordinates_lower
    (D : CompactWeightData (originalSymplecticCartanPair r))
    (B : symmetricMatrices (Fin r)) :
    symplecticNativeLower (originalNativeSymplecticMatrixCoordinates r) D B =
      -symplecticNativeUpper (originalSymplecticMatrixCoordinates r) D B :=
  symplecticNativePhaseLower (originalSymplecticMatrixCoordinates r) D B

end ClassicalFPP.SectionFour
