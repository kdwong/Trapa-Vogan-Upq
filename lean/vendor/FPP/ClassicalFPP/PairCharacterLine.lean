import SharedGK.CharacterTwists.Characters
import ClassicalFPP.PairTrivialCoefficients

/-! The algebraic pair module on the line of an arbitrary character. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairCharacter

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (η : PairCharacter P)

/-- A character acting on the scalar field. -/
abbrev line : Representations.{0} P :=
  pairCharacterTwist η (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))

abbrev coordinate : η.line.V ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ

theorem line_action (Y : g) (v : η.line.V) :
    η.coordinate (η.line.action Y v) = η.differential Y * η.coordinate v := by
  change (pairCharacterTwist η (Representations.trivialCoefficients P
    (ModuleCat.of ℂ ℂ))).action Y v = _
  rw [pairCharacterTwist_action]
  change (0 : ℂ) + η.differential Y * η.coordinate v = _
  rw [zero_add]

theorem line_atPoint (p : A →ₐ[ℂ] ℂ) (v : η.line.V) :
    η.coordinate (atPoint p η.line.coaction v) =
      p (η.value : A) * η.coordinate v := by
  have h := pairCharacterTwist_atPoint η (Representations.trivialCoefficients P
    (ModuleCat.of ℂ ℂ)) p v
  have ht := Representations.trivialCoefficients_atPoint P p (ModuleCat.of ℂ ℂ) v
  exact h.trans (congrArg (fun w : ℂ ↦ p (η.value : A) * w) ht)

end PairCharacter
end ClassicalFPP
