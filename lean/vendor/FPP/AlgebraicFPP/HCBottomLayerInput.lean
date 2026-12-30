import AlgebraicFPP.HCObject
import ClassicalFPP.CompactBottomCartan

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

variable {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}

/-- The ambient lowest type and the hypotheses for applying Theorem 2.3.
All representation-theoretic conclusions are supplied by the theorem. -/
structure BottomLayerInput (C : BottomLayerCartan D Q) (X : HC.{u} R.pair) where
  lowestType : CompactType A₀
  weight : C.Weight
  lambdaA : C.Weight
  irreducible : (inCoordinates R X).IsIrreducible
  lowest : D.IsLowest (inCoordinates R X).coaction lowestType
  highest : D.IsHighestWeight lowestType weight
  dominant : C.compactDominant weight
  projection : C.IsLambdaA weight lambdaA
  contains : C.ContainsLambdaAParabolic lambdaA

end ClassicalFPP.ABPTV
