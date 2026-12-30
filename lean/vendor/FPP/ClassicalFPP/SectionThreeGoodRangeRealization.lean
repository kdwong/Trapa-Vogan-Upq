import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.SectionThreeTypeARange
import ClassicalFPP.SectionThreeTerminalRange

noncomputable section

open LieAlgebra Module
open scoped TensorProduct BigOperators Classical

namespace ClassicalFPP.SectionThree

universe u w

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

/-- The good-range irreducibility input, stated for actual normalized
middle-degree cohomological induction. This is the external range theorem
used in the paper, not an axiom or a proof of that theorem. -/
def GoodRangeInductionIrreducibilityStatement (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] : Prop :=
  ∀ (Z : Representations.{u} Q.leviPair) (param : Module.Dual ℂ Q.C.h),
    Z.IsHarishChandra → Z.IsIrreducible → Q.HasLeviInfinitesimalCharacter Z param →
      (∀ β, 0 < Q.shiftedPairing param β) →
        (Q.rightCohomologicalInduction Q.degree Z).IsIrreducible

/-- The standard root coordinates and the grading defining one unitary
factor in a classical Levi of type B, C, or D. -/
structure ClassicalSegmentCoordinates (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (param : Module.Dual ℂ Q.C.h) (κ : Type w) [Fintype κ] where
  form : Q.C.rootSystem.InvariantForm
  basis : Basis κ ℂ (Module.Dual ℂ Q.C.h)
  scale : ℂ
  scale_ne : scale ≠ 0
  gram : ∀ i j, form.form (basis i) (basis j) = if i = j then scale else 0
  segment : Set κ
  grading : ∀ i, basis i Q.grading = if i ∈ segment then 1 else 0
  roots : ∀ β, IsClassicalCoordinateRoot basis (Q.C.rootSystem.root β)

/-- Standard type A coordinates, allowing their central linear relation
and the common central translation of the grading. -/
structure TypeASegmentCoordinates (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (param : Module.Dual ℂ Q.C.h) (κ : Type w) [Fintype κ] where
  form : Q.C.rootSystem.InvariantForm
  coordinate : κ → Module.Dual ℂ Q.C.h
  scale : ℂ
  common : ℂ
  gradingShift : ℂ
  scale_ne : scale ≠ 0
  gram : ∀ i j, form.form (coordinate i) (coordinate j) =
    (if i = j then scale else 0) + common
  segment : Set κ
  grading : ∀ i, coordinate i Q.grading = (if i ∈ segment then 1 else 0) + gradingShift
  roots : ∀ β, ∃ i j, i ≠ j ∧ Q.C.rootSystem.root β = coordinate i - coordinate j
  weight : κ → ℂ
  parameter : param + Q.rhoU = ∑ i, weight i • coordinate i

end ClassicalFPP.SectionThree
