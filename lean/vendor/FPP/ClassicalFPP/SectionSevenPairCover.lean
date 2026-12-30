import ClassicalFPP.SectionFourPairConjugationTransport

/-! Pullback of an algebraic pair of modules through a covering
homomorphism compatible with the real forms. -/

noncomputable section
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

variable {B C g h : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q}

/-- A morphism of real algebraic pairs inducing an isomorphism
of Lie algebras and an injection on compact coordinate algebras. -/
structure PairCover (Γ : PairConjugation P) (γ : PairConjugation Q) where
  coordinates : B →ₐc[ℂ] C
  injective : Function.Injective coordinates
  points : AlgebraicPointsSeparate C
  lie : h ≃ₗ⁅ℂ⁆ g
  inclusion : ∀ Y : AlgebraicGroupLieAlgebra ℂ C,
    lie (Q.inclusion Y) = P.inclusion (coordinateTangentMap coordinates Y)
  adjoint : ∀ (p : C →ₐ[ℂ] ℂ) z,
    lie (atPoint p Q.adjoint z) = atPoint (p.comp coordinates.toAlgHom) P.adjoint (lie z)
  lie_conjugation : ∀ z, lie (γ.lie z) = Γ.lie (lie z)
  compact_conjugation : ∀ z, coordinates (Γ.coordinate.equiv z) =
    γ.coordinate.equiv (coordinates z)

namespace PairCover

variable (F : PairCover Γ γ) (Z : Representations.{0} P)

/-- The original vector space with its action pulled back. -/
abbrev pull : Representations.{0} Q :=
  pairCoordinateTransport P Q F.coordinates F.lie.toLieHom F.inclusion F.adjoint F.points Z

theorem pull_form (H : Z.InvariantHermitianForm Γ) :
    ∃ G : (F.pull Z).InvariantHermitianForm γ, G.toForm = H.toForm :=
  exists_pairCoordinateTransport_form P Q F.coordinates F.lie.toLieHom
    F.lie.injective Γ γ.coordinate γ.lie F.lie_conjugation F.compact_conjugation
    F.inclusion F.adjoint F.points Z H

end PairCover
end ClassicalFPP.SectionSeven
