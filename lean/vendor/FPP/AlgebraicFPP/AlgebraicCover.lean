import ClassicalFPP.SectionSevenPairCover

/-! Coverings of algebraic pairs and pullback of their modules. -/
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

/-- A homomorphism of algebraic Harish-Chandra pairs inducing an
isomorphism of Lie algebras and a dominant map on the compact groups.
No choice of real form is needed, including on the parabolic pair. -/
structure AlgebraicCover (P : GKCoordinates A g) (Q : GKCoordinates B h) where
  coordinates : A →ₐc[ℂ] B
  injective : Function.Injective coordinates
  points : AlgebraicPointsSeparate B
  lie : h ≃ₗ⁅ℂ⁆ g
  inclusion : ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
    lie (Q.inclusion Y) = P.inclusion (coordinateTangentMap coordinates Y)
  adjoint : ∀ (p : B →ₐ[ℂ] ℂ) z,
    lie (atPoint p Q.adjoint z) = atPoint (p.comp coordinates.toAlgHom) P.adjoint (lie z)

variable {P : GKCoordinates A g} {Q : GKCoordinates B h}
  {Γ : PairConjugation P} {γ : PairConjugation Q}

def SectionSeven.PairCover.algebraic (F : SectionSeven.PairCover Γ γ) : AlgebraicCover P Q :=
  ⟨F.coordinates,F.injective,F.points,F.lie,F.inclusion,F.adjoint⟩

namespace AlgebraicCover
variable [P.Presentation] [Q.Presentation] (F : AlgebraicCover P Q)

abbrev pullFunctor : Representations.{0} P ⥤ Representations.{0} Q :=
  pairCoordinateTransportFunctor P Q F.coordinates F.lie.toLieHom F.inclusion F.adjoint F.points

abbrev pull (X : Representations.{0} P) : Representations.{0} Q := F.pullFunctor.obj X

theorem pull_action (X : Representations.{0} P) :
    (F.pull X).action = X.action.comp F.lie.toLieHom := rfl

theorem pull_coaction (X : Representations.{0} P) :
    (F.pull X).coaction = corestrictRationalComodule F.coordinates.toCoalgHom X.coaction :=
  pairCoordinateTransport_coaction P Q F.coordinates F.lie.toLieHom F.inclusion F.adjoint F.points X

theorem pull_linear {X Y : Representations.{0} P} (f : X ⟶ Y) :
    linearMap (F.pullFunctor.map f) = linearMap f := rfl

end AlgebraicCover

end ClassicalFPP
