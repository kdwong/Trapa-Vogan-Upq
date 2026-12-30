import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.Characters
import SharedGK.CharacterTwists.DeterminantData


noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

variable (E : Representations.{u} P) [FiniteDimensional ℂ E.V]

abbrev pairDeterminantCoefficient : B :=
  GKCoordinates.determinantCoefficient E.coaction

abbrev pairDeterminantCharacter (n : ℕ) : PairCharacter P :=
  GKCoordinates.determinantCharacter E.coaction E.action
    ((P.compatible_iff _ _).mp E.compatible) n

/-- The infinitesimal character of the determinant is the trace. -/
theorem pairDeterminantCharacter_one_apply (x : g) :
    (pairDeterminantCharacter E 1).differential x = LinearMap.trace ℂ E.V (E.action x) := by
  change (↑(1 : ℕ) : ℂ) * LinearMap.trace ℂ E.V (E.action x) = _
  rw [Nat.cast_one, one_mul]

@[simp] theorem pairDeterminantCharacter_one_value :
    ((pairDeterminantCharacter E 1).value : B) = pairDeterminantCoefficient E :=
  pow_one _

end ClassicalFPP
