import ClassicalFPP.CharacterRestrictionTwist
import Upq.Aq.Induction
import AlgebraicFPP.InductionStageTwist

/-! # Character twists of normalized right cohomological induction -/

noncomputable section
open CategoryTheory ClassicalFPP ClassicalFPP.SectionFour

namespace Upq.Aq.Parabolic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem character_ext {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {Q : GKCoordinates A g} {χ ψ : PairCharacter Q}
    (h : (χ.value : A) = ψ.value) (hd : ∀ x, χ.differential x = ψ.differential x) : χ = ψ := by
  cases χ
  cases ψ
  rw [PairCharacter.mk.injEq]
  exact ⟨GroupLike.ext h,LieHom.ext hd⟩

/-- Normalized inflation is compatible with character twists. -/
def inflation_twist (χ : PairCharacter P.N.parabolicPair) (ψ : PairCharacter P.pair)
    (h : PairCharactersCompatible ψ χ P.N.projection (AlgHom.id ℂ P.B))
    (Z : Representations.{0} P.pair) :
    pairCharacterTwist χ (P.N.normalizedInflationFunctor.obj Z) ≅
      P.N.normalizedInflationFunctor.obj (pairCharacterTwist ψ Z) := by
  have he : ψ.pullbackAlong P.N.projection P.N.projection_inclusion P.N.projection_adjoint = χ :=
    character_ext h.1 h.2
  rw [← he]
  exact PairCharacter.restrictionTwistIso P.N.projection P.N.projection_inclusion
    P.N.projection_adjoint P.N.determinant ψ Z

/-- Compatible characters pass through normalized induction in every degree. -/
def induction_twist (χ : PairCharacter G.pair) (κ : PairCharacter P.N.ambientPair)
    (θ : PairCharacter P.N.parabolicPair) (ψ : PairCharacter P.pair)
    (hk : PairCharactersCompatible χ κ LieHom.id P.N.compact.coordinate.toAlgHom)
    (hq : PairCharactersCompatible κ θ P.N.parabolic.incl (AlgHom.id ℂ P.B))
    (hl : PairCharactersCompatible ψ θ P.N.projection (AlgHom.id ℂ P.B))
    (Z : Representations.{0} P.pair) (j : ℕ) :
    pairCharacterTwist χ ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z) ≅
      (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj (pairCharacterTwist ψ Z) := by
  have h : P.N.stage.parabolicCharacter χ = θ :=
    character_ext (hk.1.trans hq.1) (fun x ↦ (hk.2 x.val).trans (hq.2 x))
  subst θ
  exact (P.N.stage.twist_induced χ j _ _ (P.inflation_twist _ ψ hl Z)).some

end Upq.Aq.Parabolic
