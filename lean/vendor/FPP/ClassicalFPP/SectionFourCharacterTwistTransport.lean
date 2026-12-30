import ClassicalFPP.PairTwistIrreducibility
import SharedGK.CharacterTwists.Characters
import ClassicalFPP.ExternalBottomLayer

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

/-- A character twist preserves the irreducibility of the actual constituent. -/
theorem pairCharacterTwist_irreducible (χ : PairCharacter P) (X : Representations.{u} P)
    (hX : X.IsIrreducible) : (pairCharacterTwist χ X).IsIrreducible :=
  Representations.isIrreducible_twistCharacter X hX χ.value _ χ.differential.toLinearMap
    (fun x v ↦ by
      change characterTwistAt X.V X.action χ.differential 1 x v =
        X.action x v + χ.differential x • v
      simpa only [one_mul] using characterTwistAt_apply X.action χ.differential 1 x v)
    χ.adjoint χ.tangent

/-- The same injection and quotient map exhibit the twisted selected subquotient.
No regularity assumption on an inducing parameter is required. -/
theorem pairCharacterTwist_subquotient (χ : PairCharacter P)
    (X Y N : Representations.{u} P) (i : N.V →ₗ[ℂ] Y.V) (q : N.V →ₗ[ℂ] X.V)
    (hi : N.Intertwines Y i) (hq : N.Intertwines X q)
    (hii : Function.Injective i) (hqs : Function.Surjective q) :
    (pairCharacterTwist χ N).Intertwines (pairCharacterTwist χ Y) i ∧
      (pairCharacterTwist χ N).Intertwines (pairCharacterTwist χ X) q ∧
      Function.Injective i ∧ Function.Surjective q :=
  ⟨(pairCharacterTwist_intertwines_iff χ N Y i).mpr hi,
    (pairCharacterTwist_intertwines_iff χ N X q).mpr hq, hii, hqs⟩

end ClassicalFPP.SectionFour
