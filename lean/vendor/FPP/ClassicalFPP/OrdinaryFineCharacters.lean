import ClassicalFPP.OrdinarySplitData
import ClassicalFPP.SectionFourCharacterTwistTransport

/-! Twisting a fine representation by an algebraic character. -/
noncomputable section
open Langlands.HarishChandra ClassicalFPP.SectionFour
open CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 700000
set_option maxRecDepth 2048

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

/-- A finite irreducible compact-Cartan representation of the specified
scalar differential. The compact Cartan may have nonabelian components. -/
def IsFineAt {T : GKCoordinates B l} [T.Presentation] (γ : Representations.{u} T)
    (weight : Module.Dual ℂ l) : Prop :=
  Module.Finite ℂ γ.V ∧ γ.IsIrreducible ∧ ∀ x v, γ.action x v = weight x • v

/-- The character in SRV, Proposition 4.2(a)--(b), gives the stated
differential shift on the same finite representation space. -/
theorem fine_twist {T : GKCoordinates B l} [T.Presentation] (τ : PairCharacter T)
    (source target : Module.Dual ℂ l)
    (hτ : ∀ x, τ.differential x = target x - source x)
    (γ : Representations.{u} T) (hγ : IsFineAt γ source) :
    IsFineAt (pairCharacterTwist τ γ) target := by
  refine ⟨hγ.1, pairCharacterTwist_irreducible τ γ hγ.2.1, ?_⟩
  change ∀ (x : l) (v : γ.V), (pairCharacterTwist τ γ).action x v = target x • v
  intro x v
  rw [pairCharacterTwist_action τ γ x v, hγ.2.2, hτ, ← add_smul]
  congr 1
  ring

/-- Every target fine representation is obtained by the same actual
character twist. Thus this operation gives a bijection on isomorphism
classes of fine representations, with inverse the inverse-character twist. -/
theorem fine_twist_surjective {T : GKCoordinates B l} [T.Presentation] (τ : PairCharacter T)
    (source target : Module.Dual ℂ l)
    (hτ : ∀ x, τ.differential x = target x - source x)
    (γ : Representations.{u} T) (hγ : IsFineAt γ target) :
    ∃ γ₀ : Representations.{u} T, IsFineAt γ₀ source ∧ Nonempty (pairCharacterTwist τ γ₀ ≅ γ) := by
  refine ⟨pairCharacterTwist (inversePairCharacter τ) γ, ?_, ?_⟩
  · apply fine_twist (inversePairCharacter τ) target source _ γ hγ
    intro x
    change -τ.differential x = _
    rw [hτ]
    ring
  · exact ⟨Representations.isoOfLinearEquiv (LinearEquiv.refl ℂ γ.V)
      (pairCharacterTwist_reverse_inverse_intertwines τ γ).1⟩


end ClassicalFPP.OrdinaryInduction
