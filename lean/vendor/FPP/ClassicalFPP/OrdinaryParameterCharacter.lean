import ClassicalFPP.OrdinaryNormalizedData
import ClassicalFPP.SectionFourZuckermanCentralAction

/-! Infinitesimal characters of ordinary induced modules and their prescribed quotients. -/

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open SectionFour

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L)
    (τ : PairCharacter N.parabolicData.parabolicPair)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hcentre : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      (EnvelopingCoaction.comodule P.adjoint hp).coact z.val = z.val ⊗ₜ[ℂ] (1 : A))
    (Z : Representations.{u} L)
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}

local notation "W" => pairCharacterTwist τ (N.inflationFunctor.obj Z)

include hcentre

/-- Full enveloping coinduction determines the infinitesimal character
of actual normalized ordinary induction with the specified parameter. -/
theorem parameterFunctor_hasInfinitesimalCharacter
    (hχ : HasInfinitesimalCharacter
      (EnvelopingCoinduction.action N.parabolicData.parabolic (W).action) χ) :
    HasInfinitesimalCharacter ((N.parameterFunctor τ hp).obj Z).action χ := by
  let Y : Representations.{u} N.parabolicData.ambientPair :=
    RationalCoinduction.coinduced.{u, u, u} N.parabolicData.parabolic W
      N.parabolicData.ambient_bracket
  have hY : HasInfinitesimalCharacter Y.action χ :=
    RationalCoinduction.hasInfinitesimalCharacter_of_enveloping N.parabolicData.parabolic W
      N.parabolicData.ambient_bracket hχ
  change HasInfinitesimalCharacter
    ((Representations.zuckermanFunctor (P := P) (Q := N.parabolicData.ambientPair) hp
      N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap).obj Y).action χ
  exact Representations.zuckermanFunctor_hasInfinitesimalCharacter N.parabolicData.compact hp
    hcentre Y χ hY

/-- The specified quotient of the ordinary induced representation inherits
the infinitesimal character computed on the full enveloping coinduction. -/
theorem quotient_hasInfinitesimalCharacter
    (hχ : HasInfinitesimalCharacter
      (EnvelopingCoinduction.action N.parabolicData.parabolic (W).action) χ)
    {X : Representations.{u} P} (q : (N.parameterFunctor τ hp).obj Z ⟶ X)
    (hq : Function.Surjective (Representations.linearMap q)) :
    HasInfinitesimalCharacter X.action χ := by
  let Y := (N.parameterFunctor τ hp).obj Z
  refine (N.parameterFunctor_hasInfinitesimalCharacter τ hp hcentre Z hχ).of_surjective
    (Representations.linearMap q) hq (fun a v ↦ ?_)
  letI := Y.envelopingModule
  letI := X.envelopingModule
  exact (Representations.envelopingLinearMap (Representations.morphism_intertwines q)).map_smul a v

end ClassicalFPP.OrdinaryInduction.NormalizedData
