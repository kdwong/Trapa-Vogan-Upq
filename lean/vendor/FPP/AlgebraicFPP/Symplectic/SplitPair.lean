import SharedGK.ParabolicPairs.InductionPairs
import ClassicalFPP.SectionFourOriginalCartanPair
import ClassicalFPP.SectionFourOriginalCompactSemisimple
import ClassicalFPP.SectionFourOriginalCompactConnected

/-! The algebraic Harish–Chandra pair of the split symplectic group. -/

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

/-- The constant grading has compact Levi equal to the full maximal compact group. -/
instance originalCompactFiniteType (n : ℕ) :
    Algebra.FiniteType ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) :=
  Algebra.FiniteType.equiv (compactLeviComplexCoordinate_finiteType n (fun _ ↦ 0))
    (compactConstantLevelOriginalEquiv n 0).symm.toAlgEquiv

/-- The complex algebraic pair with compact factor the complexification of $U(n)$. -/
abbrev splitSymplecticPair (n : ℕ) :=
  ABPTV.ambient (originalSymplecticCartanPair n) (originalCompact_isLinearlyReductive n)

/-- Coefficients of algebraic representations in the original compact coordinates. -/
instance (priority := 100) splitSymplecticPresentation (n : ℕ) :
    (originalSymplecticCartanPair n).pairCoordinates.Presentation :=
  ABPTV.ambientPresentation (originalSymplecticCartanPair n) (originalCompact_isLinearlyReductive n)

end ClassicalFPP.SectionFour
