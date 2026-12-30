import SharedGK.Modules.Basic
import SharedGK.LieInduction.Lie

/-! Restriction of an algebraic pair and of its coordinates. -/

noncomputable section

open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule

namespace ClassicalFPP.GKCoordinates.Presentation

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} (R : P.Presentation)
  {U : LieSubalgebra ℂ g} (Q : GKCoordinates A U)
  (hi : U.incl.comp Q.inclusion = P.inclusion)
  (hc : (U.incl.toLinearMap.rTensor A).comp Q.adjoint.coact =
    P.adjoint.coact.comp U.incl.toLinearMap)

include hi hc in
/-- An invariant Lie subalgebra containing the infinitesimal compact action. -/
theorem stable : R.pair.Stable U where
  contains Y := by
    rw [← R.embedding, ← hi]
    exact (Q.inclusion (R.tangent Y)).property
  invariant k x hx := by
    let y : U := ⟨x, hx⟩
    have e : R.pair.adjoint k x = U.incl (atPoint (R.point k) Q.adjoint y) :=
      (LinearMap.congr_fun (R.adjoint k) x).symm.trans
        (atPoint_natural (R.point k) U.incl.toLinearMap hc y)
    rw [e]
    exact (atPoint (R.point k) Q.adjoint y).property

/-- The prescribed coaction presents the restriction of the original
adjoint action on the same algebraic group. -/
def subalgebra : Q.Presentation where
  K := R.K
  pair := (R.stable Q hi hc).pair
  coord := R.coord
  tangent := R.tangent
  onto := R.onto
  differential := R.differential
  embedding Y := Subtype.ext ((DFunLike.congr_fun hi (R.tangent Y)).trans (R.embedding Y))
  adjoint k := LinearMap.ext fun x ↦ Subtype.ext
    ((atPoint_natural (R.point k) U.incl.toLinearMap hc x).symm.trans
      (LinearMap.congr_fun (R.adjoint k) (U.incl x)))

include hi hc in
theorem restricted_adjoint (k : R.K) (x : U) :
    (R.stable Q hi hc).adjoint k x = atPoint (R.point k) Q.adjoint x :=
  (LinearMap.congr_fun ((R.subalgebra Q hi hc).adjoint k) x).symm

end ClassicalFPP.GKCoordinates.Presentation
