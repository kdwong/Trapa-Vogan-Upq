import ClassicalFPP.SectionFourRelativeNormalizedInduction

/-! The full-Cartan half-trace of genuine relative normalized induction. -/

noncomputable section
open LieAlgebra
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
universe u v
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  {h : Type v} [LieRing h] [LieAlgebra ℂ h]

/-- Half the trace on the actual relative nilradical along a specified
Cartan section into the relative parabolic. -/
def relativeFullCartanRho (N : RelativeNormalizedInductionData P L)
    (i : h →ₗ⁅ℂ⁆ N.parabolic) : Module.Dual ℂ h :=
  letI := N.radical_finite
  (1 / 2 : ℂ) • (LinearMap.trace ℂ N.radical.V).comp (N.radical.action.toLinearMap.comp i.toLinearMap)

theorem relativeFullCartanRho_apply (N : RelativeNormalizedInductionData P L)
    (i : h →ₗ⁅ℂ⁆ N.parabolic) (H : h) :
    relativeFullCartanRho N i H = (1 / 2 : ℂ) * LinearMap.trace ℂ N.radical.V (N.radical.action (i H)) := rfl

/-- The actual relative determinant differential restricts to twice the
relative full-Cartan half-trace. -/
theorem relativeDeterminant_fullCartan (N : RelativeNormalizedInductionData P L)
    (i : h →ₗ⁅ℂ⁆ N.parabolic) :
    N.determinant.differential.toLinearMap.comp i.toLinearMap = 2 • relativeFullCartanRho N i := by
  letI := N.radical_finite
  ext H
  change N.determinant.differential (i H) = _
  rw [RelativeNormalizedInductionData.determinant, pairDeterminantCharacter_one_apply,
    LinearMap.smul_apply, relativeFullCartanRho_apply]
  ring

end ClassicalFPP.SectionFour
