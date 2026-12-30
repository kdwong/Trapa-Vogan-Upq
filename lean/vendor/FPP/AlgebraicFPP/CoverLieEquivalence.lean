import AlgebraicFPP.AlgebraicCover
import ClassicalFPP.RationalConnectedIntertwiners
import SharedGK.CharacterTwists.Characters

/-! Comparison of translated pullbacks by Lie intertwiners on connected coverings. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

theorem Representations.intertwines_of_lie
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (X Y : Representations.{0} Q)
    (f : X.V →ₗ[ℂ] Y.V) (h : ∀ x v, f (X.action x v) = Y.action x (f v)) :
    X.Intertwines Y f := by
  letI := X.coaction
  letI := Y.coaction
  refine ⟨h,Eq.symm (colinear_of_lieIntertwining_of_connected S.separates hc f ?_)⟩
  intro D v
  have he := h (Q.inclusion D) v
  rw [X.differential,Y.differential] at he
  exact he

/-- Comparison on a common connected covering by a linear equivalence
intertwining the Lie actions after adding the differential of a character. -/
def AlgebraicCover.twistIso
    {C l : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing l] [LieAlgebra ℂ l]
    {T : GKCoordinates C l} [T.Presentation]
    (b : AlgebraicCover P Q) (c : AlgebraicCover T Q)
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (χ : PairCharacter Q) (Z : Representations.{0} P) (X : Representations.{0} T)
    (f : Z.V ≃ₗ[ℂ] X.V)
    (hf : ∀ x v, f (Z.action (b.lie x) v) + χ.differential x • f v = X.action (c.lie x) (f v)) :
    pairCharacterTwist χ (b.pull Z) ≅ c.pull X := by
  refine isoOfLinearEquiv f (Representations.intertwines_of_lie hc
    (pairCharacterTwist χ (b.pull Z)) (c.pull X) f.toLinearMap ?_)
  intro x v
  let w : Z.V := v
  refine (congrArg f (pairCharacterTwist_action χ (b.pull Z) x w)).trans ?_
  change f (Z.action (b.lie x) w + χ.differential x • w) = X.action (c.lie x) (f w)
  rw [map_add,map_smul,hf]

end ClassicalFPP
