import ClassicalFPP.SectionFourOriginalPositiveCompactAction
import ClassicalFPP.SectionFourPairDeterminantCharacter

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable (p q : ℕ) (a : ℝ) (ha : 0 < a) (n : ℕ)
local notation "E" => originalPositiveFactorDefiningModule p q a ha

/-- The determinant character of the actual original positive eigenspace,
with the common exponent from the ambient symplectic rank. -/
def originalPositiveFactorDeterminantCharacter := pairDeterminantCharacter E (n + 1)

theorem originalPositiveFactorDeterminant_differential
    (Y : originalRotationLeviLie (p + q) (compactFactorSignedLevel p q a)) :
    (originalPositiveFactorDeterminantCharacter p q a ha n).differential Y =
      ((n + 1 : ℕ) : ℂ) * (originalPositiveFactorLieEquiv p q a ha Y).trace := by
  change ((n + 1 : ℕ) : ℂ) * LinearMap.trace ℂ (E).V ((E).action Y) = _
  apply congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) * z)
  exact (LinearMap.trace_eq_matrix_trace ℂ (originalPositiveFactorDefiningBasis p q a ha)
    ((E).action Y)).trans
      (congrArg Matrix.trace (originalPositiveFactorDefining_action_matrix p q a ha Y))

theorem originalPositiveFactorDeterminant_compact
    (f : (ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a) →ₐ[ℂ] ℂ) :
    f ((originalPositiveFactorDeterminantCharacter p q a ha n).value :
      ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a) =
        ((originalPositiveFactorCompactMatrix p q a ha).map f).det ^ (n + 1) := by
  have hd : f (pairDeterminantCoefficient E) = (atPoint f (E).coaction).det := by
    letI := (E).coaction
    exact (det_atPoint f (E).coaction).symm
  change f (pairDeterminantCoefficient E ^ (n + 1)) = _
  rw [map_pow, hd]
  apply congrArg (fun z : ℂ ↦ z ^ (n + 1))
  exact (LinearMap.det_toMatrix (originalPositiveFactorDefiningBasis p q a ha)
    (atPoint f (E).coaction)).symm.trans
      (congrArg Matrix.det (originalPositiveFactorDefining_compact_matrix p q a ha f))

end ClassicalFPP.SectionFour
