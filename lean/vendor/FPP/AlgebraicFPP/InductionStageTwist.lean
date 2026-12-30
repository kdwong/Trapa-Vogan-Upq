import AlgebraicFPP.ParabolicInductionStage
import SharedGK.CharacterTwists.DerivedTwist
import ClassicalFPP.SectionFourRestrictedPairCharacter

/-! Twists of relative induction by characters of the ambient pair. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace InductionStage
open SectionFour
variable {P : GKCoordinates A g} [R : P.Presentation] (I : InductionStage P B)

theorem compact_compatible :
    UnitaryMatrixCoordinates.PairCompactRestriction P I.ambientPair I.compact.coordinate := by
  refine ⟨⟨I.compact.tangent, fun z ↦ (I.compact.tangent_eq z).symm,
    I.compact.inclusion_eq.symm⟩,?_⟩
  letI := P.adjoint
  apply TauCeti.Comodule.ext
  exact I.compact.adjoint_eq

def ambientCharacter (χ : PairCharacter P) : PairCharacter I.ambientPair :=
  restrictPairCharacterCompact χ I.compact.coordinate I.compact_compatible

def parabolicCharacter (χ : PairCharacter P) : PairCharacter I.parabolicPair :=
  restrictPairCharacterLie (I.ambientCharacter χ) I.parabolic.incl
    ⟨I.parabolic_inclusion,I.parabolic_adjoint⟩

theorem isCoinduced (U : Representations.{0} I.parabolicPair) :
    Representations.IsCoinduced I.parabolic.incl U (I.coinduction.obj U) :=
  RationalCoinduction.isCoinduced.{0,0,0} I.parabolic U I.ambientPresentation.preservesBracket

/-- A character of the ambient pair twists the entire induction by its
restriction to the parabolic, in every degree. -/
theorem twist_induced (χ : PairCharacter P) (n : ℕ)
    (U V : Representations.{0} I.parabolicPair)
    (e : pairCharacterTwist (I.parabolicCharacter χ) U ≅ V) :
    Nonempty (pairCharacterTwist χ (I.induced n U) ≅ I.induced n V) := by
  let ψ := I.ambientCharacter χ
  have h := pairCharacterTwist_coinduced ψ (I.parabolicCharacter χ) I.parabolic.incl
    ⟨rfl,fun _ ↦ rfl⟩ U (I.coinduction.obj U) (I.isCoinduced U)
  obtain ⟨d⟩ := h.nonempty_iso (I.isCoinduced V) e
  exact ⟨(zuckermanDerivedCharacterTwistIso I.compact R.preservesBracket χ ψ
    ⟨rfl,fun _ ↦ rfl⟩ I.ambientPresentation.preservesBracket n).app (I.coinduction.obj U) ≪≫
      (I.derived n).mapIso d⟩

end InductionStage

end ClassicalFPP
