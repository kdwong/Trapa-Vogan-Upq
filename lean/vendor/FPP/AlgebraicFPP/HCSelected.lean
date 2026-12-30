import AlgebraicFPP.HCForms
import ClassicalFPP.SectionThreeGoodRangeRealization

/-! The inducing module and the selected subquotient on the original
Harish–Chandra category. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  [R : P.pairCoordinates.Presentation]

structure SelectedCohomologicalDatum (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (X : HC.{u} R.pair) where
  inducing : Representations.{u} Q.leviPair
  parameter : Module.Dual ℂ Q.C.h
  harishChandra : inducing.IsHarishChandra
  irreducible : inducing.IsIrreducible
  character : Q.HasLeviInfinitesimalCharacter inducing parameter
  selected : Representations.IsSubquotient X.obj
    (Q.rightCohomologicalInduction Q.degree inducing)

end ClassicalFPP.ABPTV
