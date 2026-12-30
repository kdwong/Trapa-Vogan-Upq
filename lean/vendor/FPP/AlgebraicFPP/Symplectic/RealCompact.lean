import AlgebraicFPP.ReductiveLevis
import ClassicalFPP.CompactRealPoints

/-! A compact realization from the real points of an affine group. -/

noncomputable section
open Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.ABPTV.CompactRealization
open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable (A : Type) [CommRing A] [HopfAlgebra ℝ A]

local notation "G" => Spec (CommRingCat.of A)
local notation "K₀" => Langlands.AlgebraicGeometry.points ℝ G ℝ
local notation "ε" => (Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ)).symm

private local instance : TopologicalSpace K₀ := realPointsTopology G
private local instance : IsTopologicalGroup K₀ := realPoints_isTopologicalGroup («G» := G)
private local instance : T2Space K₀ := realPoints_t2Space G

/-- When the real points are compact and Zariski dense, their evaluations
supply the compact realization of the coordinate algebra. -/
def ofRealPoints (hc : CompactSpace K₀)
    (hs : SeparatingPointFamily (fun p : A →ₐ[ℝ] ℝ ↦ complexPoint A p)) :
    CompactRealization A where
  K := K₀
  compact := hc
  point := (ε).toMonoidHom
  separating := by
    intro a b h
    apply hs
    intro p
    have he := h ((ε).symm (WithConv.toConv p))
    change complexPoint A (ε ((ε).symm (WithConv.toConv p))).ofConv a =
      complexPoint A (ε ((ε).symm (WithConv.toConv p))).ofConv b at he
    simpa only [MulEquiv.apply_symm_apply] using he
  regular := CompactRealPoints.continuous_evaluation A

end ClassicalFPP.ABPTV.CompactRealization
