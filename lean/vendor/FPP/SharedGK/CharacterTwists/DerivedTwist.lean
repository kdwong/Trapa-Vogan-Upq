import SharedGK.Modules.Basic
import ClassicalFPP.CompactRestrictionFunctor
import SharedGK.CharacterTwists.CharacterAdjunction
import ClassicalFPP.ZuckermanDerived
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]

local notation "Tw" => characterTwistFunctor

variable (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter P) (ψ : PairCharacter Q)
  (hχ : PairCharactersCompatible χ ψ LieHom.id r.coordinate.toAlgHom)

local notation "c" => r.coordinate.toCoalgHom.toLinearMap
local notation "Γ" => zuckermanFunctor (Q := Q) hP c

set_option maxHeartbeats 220000

local notation "R" => restrictCompact r
local notation "Φ" => restrictCompactFunctor r

include hχ in
private theorem twistRestrictionIdentity (X : Representations.{u} P) :
    (R (pairCharacterTwist χ X)).Intertwines (pairCharacterTwist ψ (R X)) (LinearMap.id : Module.End ℂ X.V) :=
  (restrictCompact_intertwines_iff r (pairCharacterTwist χ X)
    (pairCharacterTwist ψ (R X)) (LinearMap.id : Module.End ℂ X.V)).mpr
    ((pairCharacterTwist_restriction_iff χ ψ LieHom.id r.coordinate.toAlgHom hχ X (R X)
      (LinearMap.id : Module.End ℂ X.V)).mpr
      ((restrictCompact_intertwines_iff r X (R X) (LinearMap.id : Module.End ℂ X.V)).mp (intertwines_id (R X))))

include hχ in
private def twistRestrictionIso (X : Representations.{u} P) :
    R (pairCharacterTwist χ X) ≅ pairCharacterTwist ψ (R X) :=
  isoOfLinearEquiv (X := R (pairCharacterTwist χ X)) (Y := pairCharacterTwist ψ (R X))
    (LinearEquiv.refl ℂ X.V) (twistRestrictionIdentity r χ ψ hχ X)

include hχ in
private theorem twistRestrictionIso_linear (X : Representations.{u} P) :
    linearMap (twistRestrictionIso r χ ψ hχ X).hom = (LinearMap.id : Module.End ℂ X.V) := rfl

private theorem restrictMap_linear {X Y : Representations.{u} P} (f : X ⟶ Y) :
    linearMap ((Φ).map f) = linearMap f := rfl

private theorem twistMap_linear {X Y : Representations.{u} P} (f : X ⟶ Y) :
    linearMap ((Tw χ).map f) = linearMap f := rfl

include hχ in
private def compactTwistComparison :
    Tw χ ⋙ (Φ) ≅ (Φ) ⋙ Tw ψ := by
  refine NatIso.ofComponents (fun X ↦ twistRestrictionIso r χ ψ hχ X) ?_
  intro X Y f
  apply hom_ext
  simp only [Functor.comp_map, linearMap_comp, twistRestrictionIso_linear, restrictMap_linear,
    twistMap_linear, LinearMap.comp_id, LinearMap.id_comp]
  <;> rfl

set_option maxHeartbeats 650000

include hχ in
/-- The comparison of right adjoints induced by the compatibility of twists
with restriction. -/
def zuckermanCharacterTwistIso : (Γ) ⋙ Tw χ ≅ Tw ψ ⋙ (Γ) :=
  let a := restrictCompactZuckermanAdjunction r hP
  let i := compactTwistComparison r (inversePairCharacter χ) (inversePairCharacter ψ)
    (pairCharactersCompatible_inverse χ ψ LieHom.id r.coordinate.toAlgHom hχ)
  (((untwistEquivalence χ).toAdjunction.comp a).ofNatIsoLeft i).rightAdjointUniq
    (a.comp (untwistEquivalence ψ).toAdjunction)

include hχ in
/-- The twist comparison derives in every degree,
since character twisting is an exact equivalence. -/
def zuckermanDerivedCharacterTwistIso
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) (n : ℕ) :
    zuckermanDerived hP hQ c n ⋙ Tw χ ≅ Tw ψ ⋙ zuckermanDerived hP hQ c n := by
  letI := enoughInjectives hQ
  let eP := (untwistEquivalence χ).symm
  let eQ := (untwistEquivalence ψ).symm
  letI : (Tw χ).IsEquivalence := inferInstanceAs eP.functor.IsEquivalence
  letI : (Tw ψ).IsEquivalence := inferInstanceAs eQ.functor.IsEquivalence
  letI : (Tw χ).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  letI : (Tw ψ).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact RightDerived.projectionIso (Γ) (Tw χ) (Tw ψ) (zuckermanCharacterTwistIso r hP χ ψ hχ) n

end ClassicalFPP
