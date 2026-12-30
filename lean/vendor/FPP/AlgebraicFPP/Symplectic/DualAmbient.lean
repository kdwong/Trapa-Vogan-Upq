import AlgebraicFPP.Symplectic.UnitaryFlagCoordinates
import AlgebraicFPP.Symplectic.UnitaryRealRestrictions
import AlgebraicFPP.Symplectic.PairAntiStable

/-! The real structures on the two compact restriction squares. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open UnitaryCompactCoordinates
local notation "W" => (flagElement p q : UnitaryMatrixLie p q)
local notation "π" => reverseRows p q


open ABPTV RationalComodule
namespace BlockInductionCoordinates

/-- The ambient pair with the compact Levi of the reversed parabolic. -/
def newAmbient := compactPullback P Q.dualRestriction

instance newAmbient_presentation : Q.newAmbient.Presentation :=
  closedPresentation P Q.ambientPairPresentation _ Q.dualRestriction_onto

theorem newAmbient_restriction : PairCompactRestriction P Q.newAmbient Q.dualRestriction :=
  compactPullback_restrict _ _

theorem dualRestriction_point (k : WithConv (B →ₐ[ℂ] ℂ)) :
    pointPullback Q.dualRestriction k =
      C.flagPoint * pointPullback Q.restriction k * C.flagPoint⁻¹ :=
  C.flagCoordinates_point (pointPullback Q.restriction k)

theorem dualRestriction_tangent (Y : AlgebraicGroupLieAlgebra ℂ B) :
    coordinateTangentMap Q.dualRestriction Y =
      coordinateTangentMap C.flagCoordinates.toBialgHom (coordinateTangentMap Q.restriction Y) :=
  DFunLike.congr_fun (coordinateTangentMap_comp _ _) Y

/-- Compose real conjugation with the change of compact flag. -/
def conjugateAmbient : PairAntiEquiv Q.ambientPair Q.newAmbient Q.realLevi where
  lie := F.conjugation.lie.trans (R.adjointEquiv C.flagPoint).toLinearEquiv
  bracket x y := by
    change R.adjointEquiv C.flagPoint (F.conjugation.lie ⁅x,y⁆) = _
    rw [F.conjugation.bracket]
    exact (R.adjointEquiv C.flagPoint).map_lie _ _
  adjoint k x := by
    change atPoint C.flagPoint.ofConv P.adjoint
      (F.conjugation.lie (atPoint k.ofConv Q.ambientPair.adjoint x)) =
      atPoint (Q.realLevi.point k).ofConv Q.newAmbient.adjoint
        (atPoint C.flagPoint.ofConv P.adjoint (F.conjugation.lie x))
    rw [Q.ambient_restriction.point,Q.newAmbient_restriction.point,F.conjugation.adjoint,
      Q.dualRestriction_point,PairAntiEquiv.point_real Q.realLevi_apply,
      ← atPoint_convMul,← atPoint_convMul,mul_assoc _ C.flagPoint⁻¹,
      inv_mul_cancel C.flagPoint,mul_one]
  inclusion Y := by
    change atPoint C.flagPoint.ofConv P.adjoint (F.conjugation.lie (Q.ambientPair.inclusion Y)) =
      Q.newAmbient.inclusion (Q.realLevi.tangent Y)
    rw [← Q.ambient_restriction.inclusion,← Q.newAmbient_restriction.inclusion,
      F.conjugation.inclusion,Q.dualRestriction_tangent,
      PairAntiEquiv.tangent_real Q.realLevi_apply,R.atPoint_inner_tangent]
    rfl

def oldSplitAmbient := compactPullback Q.ambientPair Q.cartanRestriction
def newSplitAmbient := compactPullback Q.newAmbient Q.cartanRestriction

instance oldSplitAmbient_presentation : Q.oldSplitAmbient.Presentation :=
  closedPresentation Q.ambientPair Q.splitLeviPairPresentation _ Q.cartanRestriction_surjective

instance newSplitAmbient_presentation : Q.newSplitAmbient.Presentation :=
  closedPresentation Q.newAmbient Q.splitLeviPairPresentation _ Q.cartanRestriction_surjective

def splitAnti : PairAntiEquiv Q.oldSplitAmbient Q.newSplitAmbient Q.realCartan :=
  Q.conjugateAmbient.pull (compactPullback_restrict _ _) (compactPullback_restrict _ _)
    Q.realCartan_apply

theorem oldBorelInclusion : PairLieInclusion Q.borelPair Q.oldSplitAmbient Q.borel.incl := by
  have e : PairLieInclusion Q.splitLeviPair Q.oldSplitAmbient Q.levi.incl :=
    restrict_inclusion (compactPullback_restrict _ _) Q.split_restriction Q.levi_inclusion
  exact Q.borel_inclusion.trans e

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
