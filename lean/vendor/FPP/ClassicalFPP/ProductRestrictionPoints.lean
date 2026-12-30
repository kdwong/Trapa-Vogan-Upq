import ClassicalFPP.ProductPairRestrictions

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section PointRestriction

variable {D F g₀ h₀ : Type u} [CommRing D] [HopfAlgebra ℂ D] [CommRing F] [HopfAlgebra ℂ F]
  [LieRing g₀] [LieAlgebra ℂ g₀] [LieRing h₀] [LieAlgebra ℂ h₀]
  {T₀ : GKCoordinates F (g₀ × h₀)} [T₀.Presentation]

theorem leftProductPairRestriction_atPoint (T₁ : GKCoordinates D g₀) [ρ₁ : T₁.Presentation]
    (r : GKCoordinates.CompactRestriction T₀ (leftProductPair (h := h₀) T₁))
    (X₀ : Representations.{u} T₀) (k : D →ₐ[ℂ] ℂ) (v : X₀.V) :
    atPoint k (leftProductPairRestriction T₁ r X₀).coaction v =
      atPoint (k.comp r.coordinate.toAlgHom) X₀.coaction v := by
  have e₀ : (leftProductPairRestriction T₁ r X₀).coaction =
      corestrictRationalComodule r.coordinate.toCoalgHom X₀.coaction :=
    ρ₁.action_injective (Representations.action_coaction (leftProductPairRestriction T₁ r X₀))
  rw [e₀,SectionFour.pairCoordinate_corestrict_atPoint]
  rfl

theorem rightProductPairRestriction_atPoint (T₂ : GKCoordinates D h₀) [ρ₂ : T₂.Presentation]
    (r : GKCoordinates.CompactRestriction T₀ (rightProductPair (g := g₀) T₂))
    (X₀ : Representations.{u} T₀) (k : D →ₐ[ℂ] ℂ) (v : X₀.V) :
    atPoint k (rightProductPairRestriction T₂ r X₀).coaction v =
      atPoint (k.comp r.coordinate.toAlgHom) X₀.coaction v := by
  have e₀ : (rightProductPairRestriction T₂ r X₀).coaction =
      corestrictRationalComodule r.coordinate.toCoalgHom X₀.coaction :=
    ρ₂.action_injective (Representations.action_coaction (rightProductPairRestriction T₂ r X₀))
  rw [e₀,SectionFour.pairCoordinate_corestrict_atPoint]
  rfl

end PointRestriction

end ClassicalFPP.Representations
