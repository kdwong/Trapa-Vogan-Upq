import AlgebraicFPP.Symplectic.RealCompact
import AlgebraicFPP.Symplectic.SplitPair
import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.SectionFourOriginalCompactRealConjugation

/-! Compact Levi subgroups in the split symplectic case. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The compact real form in the original matrix coordinates. -/
def splitCompactRealization (n : ℕ) :
    ABPTV.CompactRealization (compactSymplecticCoordinateAlgebra n) :=
  ABPTV.CompactRealization.ofRealPoints _ (compactSpace_originalCompactRealPoints n)
    (compactOriginalRealPoints_separating n)

theorem splitReductiveLevis (n : ℕ) :
    ABPTV.ReductiveLevis (originalSymplecticCartanPair n) :=
  (splitCompactRealization n).reductiveLevis (originalSymplecticCartanPair_real n)

/-- Restriction of the original pair to the compact Levi of a parabolic. -/
instance (priority := 100) splitRestrictedPresentation {n : ℕ}
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (originalSymplecticCartanPair n) B) :
    Q.ambientPair.Presentation :=
  ABPTV.restrictedPresentation Q (splitReductiveLevis n Q)

end ClassicalFPP.SectionFour
