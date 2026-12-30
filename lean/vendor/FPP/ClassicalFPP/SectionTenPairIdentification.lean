import ClassicalFPP.SectionFourPairCoordinateHarishChandra

/-! Isomorphisms of Harish-Chandra pairs and restriction to a compact subgroup. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}

/-- Compatibility of a coordinate isomorphism and a Lie isomorphism with
the inclusion of the compact Lie algebra and with the adjoint action. -/
structure Identifies (P : GKCoordinates A g) (Q : GKCoordinates B h)
    (a : A ≃ₐc[ℂ] B) (j : h ≃ₗ⁅ℂ⁆ g) : Prop where
  tangent : ∀ t, j (Q.inclusion t) = P.inclusion (coordinateTangentMap a.toBialgHom t)
  adjoint : ∀ p x, j (atPoint p Q.adjoint x) =
    atPoint (p.comp a.toBialgHom.toAlgHom) P.adjoint (j x)

namespace Identifies
variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)

def equivalence : Representations.{0} P ≌ Representations.{0} Q :=
  pairCoordinateEquivalenceOfIso P Q hB a j u.tangent u.adjoint

@[instance_reducible] def pull (X : Representations.{0} P) : Representations.{0} Q :=
  pairCoordinateTransport P Q a.toBialgHom j.toLieHom u.tangent u.adjoint hB X

theorem irreducible {X : Representations.{0} P} (hi : X.IsIrreducible) :
    (u.pull hB X).IsIrreducible :=
  pairCoordinateTransport_irreducible P Q a.toBialgHom j.toLieHom u.tangent u.adjoint
    hB X hi a.injective j.surjective

theorem action (X : Representations.{0} P) :
    (u.pull hB X).action = X.action.comp j.toLieHom := rfl

theorem coact (X : Representations.{0} P) : (u.pull hB X).coact =
    (TensorProduct.map LinearMap.id a.toBialgHom.toCoalgHom.toLinearMap).comp X.coact := by
  unfold pull Representations.coact
  rw [pairCoordinateTransport_coaction]
  rfl

section Restriction
variable {A' B' : Type} [CommRing A'] [HopfAlgebra ℂ A']
  [CommRing B'] [HopfAlgebra ℂ B'] {P' : GKCoordinates A' g} [P'.Presentation] {Q' : GKCoordinates B' h} [Q'.Presentation]
  (r : GKCoordinates.CompactRestriction P P') (s : GKCoordinates.CompactRestriction Q Q')
  (b : A' ≃ₐc[ℂ] B') (he : b.toBialgHom.comp r.coordinate = s.coordinate.comp a.toBialgHom)

omit [P.Presentation] [Q.Presentation] [P'.Presentation] [Q'.Presentation] in
include u he in
theorem restricted : Identifies P' Q' b j :=
  ⟨compactSquare_transport_inclusion P Q a.toBialgHom j.toLieHom u.tangent r s b.toBialgHom he,
   compactSquare_transport_adjoint P Q a.toBialgHom j.toLieHom u.adjoint r s b.toBialgHom he⟩

include he in
def square (v : Identifies P' Q' b j) (hB' : AlgebraicPointsSeparate B') :
    (u.equivalence hB).functor ⋙ Representations.restrictCompactFunctor s ≅
      Representations.restrictCompactFunctor r ⋙ (v.equivalence hB').functor :=
  pairTransportCompactSquare P Q a.toBialgHom j.toLieHom u.tangent u.adjoint hB
    r s b.toBialgHom he hB' v.tangent v.adjoint

end Restriction
end Identifies
end ClassicalFPP.SectionTen
