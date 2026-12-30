import AlgebraicFPP.Symplectic.BlockCoordinateProjection
import AlgebraicFPP.Symplectic.CoordinateSubpair

/-! A relative parabolic in unitary block coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour SectionTen RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

variable {A₀ B₀ g₀ l : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g₀] [LieAlgebra ℂ g₀]
  [LieRing l] [LieAlgebra ℂ l] {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation]
  {L : GKCoordinates B₀ l} [L.Presentation] {a : A₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)}
  {j : g ≃ₗ⁅ℂ⁆ g₀} {u : Identifies P₀ P a j} {N : RelativeNormalizedInductionData P₀ L}
  {Q : C.BlockInductionCoordinates d B D}


/-- Compatibility of the relative parabolic and its Levi projection
with the given matrix blocks. -/
structure RelativeCoordinates (Q : C.BlockInductionCoordinates d B D)
    (N : RelativeNormalizedInductionData P₀ L) (u : Identifies P₀ P a j) where
  subgroup : B₀ ≃ₐc[ℂ] B
  square : subgroup.toBialgHom.comp N.compact.coordinate = Q.restriction.comp a.toBialgHom
  parabolic : Q.parabolic ≃ₗ⁅ℂ⁆ N.parabolic
  parabolic_eq : ∀ x : Q.parabolic, j x.val = (parabolic x).val
  levi : Q.levi ≃ₗ⁅ℂ⁆ l
  projection : ∀ x : Q.parabolic, N.projection (parabolic x) = levi (Q.projection x)

namespace RelativeCoordinates
variable (r : Q.RelativeCoordinates N u)

theorem ambient : Identifies N.ambientPair Q.ambientPair r.subgroup j :=
  u.restricted N.compact Q.compactRestriction r.subgroup r.square

theorem on_parabolic :
    Identifies N.parabolicPair Q.parabolicPair r.subgroup r.parabolic :=
  r.ambient.subalgebras
    (OverIdentity.of_coaction _ _ N.parabolic.incl N.parabolic_inclusion N.parabolic_adjoint)
    (OverIdentity.of_coaction _ _ Q.parabolic.incl Q.parabolic_inclusion.1 Q.parabolic_inclusion.2)
    Subtype.val_injective r.parabolic_eq

private theorem levi_subpair :
    OverIdentity Q.leviPair Q.parabolicPair (LieSubalgebra.inclusion Q.levi_le) := by
  have hp := OverIdentity.of_coaction Q.parabolicPair Q.ambientPair Q.parabolic.incl
    Q.parabolic_inclusion.1 Q.parabolic_inclusion.2
  have hl := OverIdentity.of_coaction Q.leviPair Q.ambientPair Q.levi.incl
    Q.levi_inclusion.1 Q.levi_inclusion.2
  constructor
  · intro t
    exact Subtype.ext ((hl.tangent t).trans (hp.tangent t).symm)
  intro k x
  exact Subtype.ext ((hl.adjoint k x).trans
    (hp.adjoint k (LieSubalgebra.inclusion Q.levi_le x)).symm)

/-- The compact tangent and adjoint identities on the Levi follow
from those on the two parabolics. -/
theorem on_levi : Identifies L Q.leviPair r.subgroup r.levi := by
  let i := LieSubalgebra.inclusion Q.levi_le
  have hi : OverIdentity Q.leviPair Q.parabolicPair i := levi_subpair
  have hp := OverIdentity.of_coaction _ _ N.projection N.projection_inclusion N.projection_adjoint
  have e (x : Q.levi) : N.projection (r.parabolic (i x)) = r.levi x := by
    exact (r.projection (i x)).trans (congrArg r.levi (Q.projection_levi x))
  constructor
  · intro t
    rw [← e,hi.tangent,r.on_parabolic.tangent,hp.tangent]
  intro k x
  rw [← e,hi.adjoint,r.on_parabolic.adjoint,hp.adjoint,e]

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
