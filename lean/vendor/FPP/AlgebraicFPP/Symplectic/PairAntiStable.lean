import AlgebraicFPP.Symplectic.PairAntiImage
import AlgebraicFPP.Symplectic.ClosedRestrictionSquare

/-! Restriction of conjugate-linear isomorphisms to closed subpairs. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B g h : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}
  {γ : CoordinateConjugation B}


open UnitaryMatrixCoordinates
namespace PairAntiEquiv
variable (E : PairAntiEquiv P Q γ) (U : LieSubalgebra ℂ g)

theorem stable_image (hU : StableLie P U) : StableLie Q (E.image U) where
  contains Y := by
    change E.symm.lie (Q.inclusion Y) ∈ U
    rw [E.symm.inclusion]
    exact hU.contains _
  invariant p x hx := by
    change E.symm.lie (atPoint (toConv p).ofConv Q.adjoint x) ∈ U
    rw [E.symm.adjoint]
    exact hU.invariant _ _ hx

/-- Restriction to the source subalgebra and its image. -/
def subpair {L : GKCoordinates B U} {M : GKCoordinates B (E.image U)}
    (hL : PairLieInclusion L P U.incl) (hM : PairLieInclusion M Q (E.image U).incl) :
    PairAntiEquiv L M γ where
  lie := E.sub U
  bracket := E.sub_bracket U
  adjoint p x := by
    apply Subtype.ext
    change E.lie (U.incl (atPoint p.ofConv L.adjoint x)) =
      (E.image U).incl (atPoint (γ.point p).ofConv M.adjoint (E.sub U x))
    rw [hL.point,hM.point,E.adjoint]
    rfl
  inclusion D := by
    apply Subtype.ext
    change E.lie (U.incl (L.inclusion D)) = (E.image U).incl (M.inclusion (γ.tangent D))
    exact (congrArg E.lie (DFunLike.congr_fun hL.1 D)).trans
      ((E.inclusion D).trans (DFunLike.congr_fun hM.1 _).symm)

variable {D : Type} [CommRing D] [HopfAlgebra ℂ D] {δ : CoordinateConjugation D}
  {r : B →ₐc[ℂ] D}

theorem point_real (he : ∀ b, δ.equiv (r b) = r (γ.equiv b)) (p : WithConv (D →ₐ[ℂ] ℂ)) :
    pointPullback r (δ.point p) = γ.point (pointPullback r p) := by
  apply WithConv.ofConv_injective
  ext b
  change conj (p.ofConv (δ.equiv (r b))) = conj (p.ofConv (r (γ.equiv b)))
  rw [he]

theorem tangent_real (he : ∀ b, δ.equiv (r b) = r (γ.equiv b))
    (Y : AlgebraicGroupLieAlgebra ℂ D) :
    coordinateTangentMap r (δ.tangent Y) = γ.tangent (coordinateTangentMap r Y) := by
  apply tangentFunctional_injective
  rw [← γ.functional_tangent,coordinateTangentMap_functional,coordinateTangentMap_functional,
    ← δ.functional_tangent]
  ext b
  change conj (tangentFunctional D Y (δ.equiv (r b))) =
    conj (tangentFunctional D Y (r (γ.equiv b)))
  rw [he]

/-- Restriction along a real morphism of compact groups. -/
def pull {L : GKCoordinates D g} {M : GKCoordinates D h}
    (hL : PairCompactRestriction P L r) (hM : PairCompactRestriction Q M r)
    (he : ∀ b, δ.equiv (r b) = r (γ.equiv b)) :
    PairAntiEquiv L M δ where
  lie := E.lie
  bracket := E.bracket
  adjoint p x := by rw [hL.point,hM.point,E.adjoint,point_real he]
  inclusion Y := by rw [← hL.inclusion,← hM.inclusion,E.inclusion,tangent_real he]

end PairAntiEquiv
end ClassicalFPP
