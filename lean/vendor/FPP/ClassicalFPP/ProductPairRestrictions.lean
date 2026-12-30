import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.ParabolicInflation
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.PointRepresentation
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import Mathlib.Algebra.Lie.Prod

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

section Pairs

variable {C g h : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- The first compact factor acts trivially on the second Lie factor. -/
def leftProductPair (Q : GKCoordinates C g) : GKCoordinates C (g × h) where
  inclusion := (LieHom.inl ℂ g h).comp Q.inclusion
  adjoint := product Q.adjoint (trivial : TauCeti.Comodule ℂ C h)

/-- The second compact factor acts trivially on the first Lie factor. -/
def rightProductPair (Q : GKCoordinates C h) : GKCoordinates C (g × h) where
  inclusion := (LieHom.inr ℂ g h).comp Q.inclusion
  adjoint := product (trivial : TauCeti.Comodule ℂ C g) Q.adjoint

private theorem leftProductPair_inl (Q : GKCoordinates C g) :
    ((LieHom.inl ℂ g h).toLinearMap.rTensor C).comp Q.adjoint.coact =
      (leftProductPair (h := h) Q).adjoint.coact.comp (LieHom.inl ℂ g h).toLinearMap := by
  let _ := Q.adjoint
  let d : TauCeti.Comodule ℂ C h := trivial
  let _ := d
  let _ := product Q.adjoint d
  exact (productLift Q.adjoint d (Hom.id ℂ C g) 0).map_coact

private theorem rightProductPair_inr (Q : GKCoordinates C h) :
    ((LieHom.inr ℂ g h).toLinearMap.rTensor C).comp Q.adjoint.coact =
      (rightProductPair (g := g) Q).adjoint.coact.comp (LieHom.inr ℂ g h).toLinearMap := by
  let _ := Q.adjoint
  let d : TauCeti.Comodule ℂ C g := trivial
  let _ := d
  let _ := product d Q.adjoint
  exact (productLift d Q.adjoint 0 (Hom.id ℂ C h)).map_coact

private theorem atPoint_product
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C W)
    (p : C →ₐ[ℂ] ℂ) (v : V × W) :
    atPoint p (product c d) v = (atPoint p c v.1, atPoint p d v.2) := by
  let _ := c
  let _ := d
  let _ := product c d
  apply Prod.ext
  · exact (atPoint_natural p (productFst c d).toLinearMap (productFst c d).map_coact v).symm
  · exact (atPoint_natural p (productSnd c d).toLinearMap (productSnd c d).map_coact v).symm

private theorem atPoint_trivial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : C →ₐ[ℂ] ℂ) (v : V) : atPoint p (trivial : TauCeti.Comodule ℂ C V) v = v := by
  change LinearMap.tensorComponent p.toLinearMap (v ⊗ₜ[ℂ] (1 : C)) = v
  simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]

private theorem leftProductPair_mixed (Q : GKCoordinates C g) (p : C →ₐ[ℂ] ℂ) (Y : h) :
    atPoint p (leftProductPair (h := h) Q).adjoint (0, Y) = (0, Y) := by
  change atPoint p (product Q.adjoint (trivial : TauCeti.Comodule ℂ C h)) (0, Y) = _
  simp only [atPoint_product, atPoint_trivial, map_zero]

private theorem rightProductPair_mixed (Q : GKCoordinates C h) (p : C →ₐ[ℂ] ℂ) (Z : g) :
    atPoint p (rightProductPair (g := g) Q).adjoint (Z, 0) = (Z, 0) := by
  change atPoint p (product (trivial : TauCeti.Comodule ℂ C g) Q.adjoint) (Z, 0) = _
  simp only [atPoint_product, atPoint_trivial, map_zero]

end Pairs

section Restrictions

universe u

variable {C D g h : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates C (g × h)}

private theorem restriction_adjoint_atPoint
    {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    {S : GKCoordinates C L} {T : GKCoordinates D L}
    (r : GKCoordinates.CompactRestriction S T) (p : D →ₐ[ℂ] ℂ) (Z : L) :
    atPoint p T.adjoint Z = atPoint (p.comp r.coordinate.toAlgHom) S.adjoint Z := by
  change LinearMap.tensorComponent p.toLinearMap (T.adjoint.coact Z) = _
  rw [LinearMap.congr_fun r.adjoint_eq]
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap (S.adjoint.coact Z)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

/-- Restriction to the first factor on the original vector space. -/
@[instance_reducible] def leftProductPairRestriction [P.Presentation]
    (Q : GKCoordinates D g) [S : Q.Presentation]
    (r : GKCoordinates.CompactRestriction P (leftProductPair (h := h) Q))
    (X : Representations.{u} P) : Representations.{u} Q :=
  SectionFour.pairCoordinateTransport P Q r.coordinate (LieHom.inl ℂ g h)
    (fun E ↦ by
      have ht : coordinateTangentMap r.coordinate E = r.tangent E :=
        tangentFunctional_injective ((coordinateTangentMap_functional r.coordinate E).trans
          (r.tangent_eq E))
      rw [ht]
      exact DFunLike.congr_fun r.inclusion_eq E)
    (fun p x ↦
      (atPoint_natural p (LieHom.inl ℂ g h).toLinearMap (leftProductPair_inl Q) x).symm.trans
        (restriction_adjoint_atPoint r p _)) S.separates X

/-- Restriction to the second factor on the original vector space. -/
@[instance_reducible] def rightProductPairRestriction [P.Presentation]
    (Q : GKCoordinates D h) [S : Q.Presentation]
    (r : GKCoordinates.CompactRestriction P (rightProductPair (g := g) Q))
    (X : Representations.{u} P) : Representations.{u} Q :=
  SectionFour.pairCoordinateTransport P Q r.coordinate (LieHom.inr ℂ g h)
    (fun E ↦ by
      have ht : coordinateTangentMap r.coordinate E = r.tangent E :=
        tangentFunctional_injective ((coordinateTangentMap_functional r.coordinate E).trans
          (r.tangent_eq E))
      rw [ht]
      exact DFunLike.congr_fun r.inclusion_eq E)
    (fun p x ↦
      (atPoint_natural p (LieHom.inr ℂ g h).toLinearMap (rightProductPair_inr Q) x).symm.trans
        (restriction_adjoint_atPoint r p _)) S.separates X

/-- The first compact restriction fixes the second Lie factor in the original pair. -/
theorem leftProductPairRestriction_mixed_adjoint (Q : GKCoordinates D g)
    (r : GKCoordinates.CompactRestriction P (leftProductPair (h := h) Q))
    (p : D →ₐ[ℂ] ℂ) (Y : h) :
    atPoint (p.comp r.coordinate.toAlgHom) P.adjoint (0, Y) = (0, Y) :=
  (restriction_adjoint_atPoint r p (0, Y)).symm.trans (leftProductPair_mixed Q p Y)

/-- The second compact restriction fixes the first Lie factor in the original pair. -/
theorem rightProductPairRestriction_mixed_adjoint (Q : GKCoordinates D h)
    (r : GKCoordinates.CompactRestriction P (rightProductPair (g := g) Q))
    (p : D →ₐ[ℂ] ℂ) (Z : g) :
    atPoint (p.comp r.coordinate.toAlgHom) P.adjoint (Z, 0) = (Z, 0) :=
  (restriction_adjoint_atPoint r p (Z, 0)).symm.trans (rightProductPair_mixed Q p Z)

end Restrictions

end ClassicalFPP
