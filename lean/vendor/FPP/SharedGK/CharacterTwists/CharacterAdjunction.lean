import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.CharacterRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP

universe u

variable {A B g h : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]

/-- An inverse character moves a twist across the full intertwining space. -/
theorem pairCharacterTwist_move_right {P : GKCoordinates A g} [P.Presentation] (χ : PairCharacter P)
    (X Y : Representations.{u} P) (f : X.V →ₗ[ℂ] Y.V) :
    X.Intertwines (pairCharacterTwist χ Y) f ↔
      (pairCharacterTwist (inversePairCharacter χ) X).Intertwines Y f :=
  pairCharacterTwist_move_right_restriction χ χ LieHom.id (AlgHom.id ℂ A)
    ⟨rfl, fun _ ↦ rfl⟩ X Y f

/-- Character twisting preserves injective objects in the category of
all modules for the pair, without a finiteness assumption. -/
theorem pairCharacterTwist_injective {P : GKCoordinates A g} [P.Presentation] (χ : PairCharacter P)
    (I : Representations.{u} P) (hI : I.IsInjective) : (pairCharacterTwist χ I).IsInjective := by
  intro X Y i f hi hii hf
  have hi' := (pairCharacterTwist_intertwines_iff (inversePairCharacter χ) X Y i).mpr hi
  have hf' := (pairCharacterTwist_move_right χ X I f).mp hf
  obtain ⟨F, hF, he⟩ := hI (pairCharacterTwist (inversePairCharacter χ) X)
    (pairCharacterTwist (inversePairCharacter χ) Y) i f hi' hii hf'
  exact ⟨F, (pairCharacterTwist_move_right χ Y I F).mpr hF, he⟩

/-- Compatible characters commute with actual algebraic coinduction;
the original evaluation map remains its adjunction counit. -/
theorem pairCharacterTwist_coinduced {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates A h} [Q.Presentation]
    (χ : PairCharacter P) (ψ : PairCharacter Q) (j : h →ₗ⁅ℂ⁆ g)
    (hc : PairCharactersCompatible χ ψ j (AlgHom.id ℂ A))
    (Z : Representations.{u} Q) (M : Representations.{u} P) (hM : Representations.IsCoinduced j Z M) :
    Representations.IsCoinduced j (pairCharacterTwist ψ Z) (pairCharacterTwist χ M) := by
  obtain ⟨e, he, hu⟩ := hM
  refine ⟨e, (pairCharacterTwist_restriction_iff χ ψ j (AlgHom.id ℂ A) hc M Z e).mpr he, ?_⟩
  intro Y f hf
  have hf' := (pairCharacterTwist_move_right_restriction χ ψ j (AlgHom.id ℂ A) hc Y Z f).mp hf
  obtain ⟨F, hF, huniq⟩ := hu (pairCharacterTwist (inversePairCharacter χ) Y) f hf'
  refine ⟨F, ⟨(pairCharacterTwist_move_right χ Y M F).mpr hF.1, hF.2⟩, ?_⟩
  intro G hG
  exact huniq G ⟨(pairCharacterTwist_move_right χ Y M G).mp hG.1, hG.2⟩

/-- Compatible characters commute with the actual compact Zuckerman
adjunction, retaining the original evaluation map. -/
theorem pairCharacterTwist_zuckerman {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
    (χ : PairCharacter P) (ψ : PairCharacter Q) (r : A →ₐ[ℂ] B)
    (hc : PairCharactersCompatible χ ψ LieHom.id r)
    (M : Representations.{u} Q) (N : Representations.{u} P) (e : N.V →ₗ[ℂ] M.V)
    (hN : Representations.IsZuckerman r.toLinearMap M N e) :
    Representations.IsZuckerman r.toLinearMap (pairCharacterTwist ψ M) (pairCharacterTwist χ N) e := by
  refine ⟨(pairCharacterTwist_restriction_iff χ ψ LieHom.id r hc N M e).mpr hN.1, ?_⟩
  intro Y f hf
  have hf' := (pairCharacterTwist_move_right_restriction χ ψ LieHom.id r hc Y M f).mp hf
  obtain ⟨F, hF, huniq⟩ := hN.2 (pairCharacterTwist (inversePairCharacter χ) Y) f hf'
  refine ⟨F, ⟨(pairCharacterTwist_move_right χ Y N F).mpr hF.1, hF.2⟩, ?_⟩
  intro G hG
  exact huniq G ⟨(pairCharacterTwist_move_right χ Y N G).mp hG.1, hG.2⟩

end ClassicalFPP
