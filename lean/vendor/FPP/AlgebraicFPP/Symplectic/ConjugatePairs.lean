import ClassicalFPP.PairHermitianDualFunctor

/-! Lie subalgebras exchanged by conjugation at fixed compact subgroup. -/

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
variable {B g h : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}
  {γ : CoordinateConjugation B}

theorem CoordinateConjugation.tangent_twice (γ : CoordinateConjugation B)
    (D : AlgebraicGroupLieAlgebra ℂ B) : γ.tangent (γ.tangent D) = D := by
  apply Subtype.ext
  ext b
  change γ.equiv (γ.equiv (D.val (γ.equiv (γ.equiv b)))) = D.val b
  rw [γ.involutive b,γ.involutive]

theorem CoordinateConjugation.symm_equiv (γ : CoordinateConjugation B) :
    γ.equiv.symm = γ.equiv := by
  apply LinearEquiv.ext
  intro b
  apply γ.equiv.injective
  rw [γ.equiv.apply_symm_apply,γ.involutive]

/-- Isomorphism of the conjugate of a pair with a second pair over
the same real compact group. -/
structure PairAntiEquiv (P : GKCoordinates B g) (Q : GKCoordinates B h)
    (γ : CoordinateConjugation B) where
  lie : g ≃ₛₗ[starRingEnd ℂ] h
  bracket : ∀ x y, lie ⁅x,y⁆ = ⁅lie x,lie y⁆
  adjoint : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x,
    lie (atPoint p.ofConv P.adjoint x) =
      atPoint (γ.point p).ofConv Q.adjoint (lie x)
  inclusion : ∀ D, lie (P.inclusion D) = Q.inclusion (γ.tangent D)

def PairConjugation.anti (δ : PairConjugation P) : PairAntiEquiv P P δ.coordinate where
  lie := δ.lie
  bracket := δ.bracket
  adjoint := δ.adjoint
  inclusion := δ.inclusion

namespace PairAntiEquiv
variable (E : PairAntiEquiv P Q γ)

def symm : PairAntiEquiv Q P γ where
  lie := E.lie.symm
  bracket x y := by
    apply E.lie.injective
    rw [E.lie.apply_symm_apply,E.bracket,E.lie.apply_symm_apply,E.lie.apply_symm_apply]
  adjoint p x := by
    apply E.lie.injective
    rw [E.lie.apply_symm_apply,E.adjoint,γ.point_involutive p,E.lie.apply_symm_apply]
  inclusion D := by
    apply E.lie.injective
    rw [E.lie.apply_symm_apply,E.inclusion,γ.tangent_twice]

end PairAntiEquiv
end ClassicalFPP
