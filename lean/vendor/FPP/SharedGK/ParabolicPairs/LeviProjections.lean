import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.InductionPairs
import SharedGK.Normalization.Opposed
import SharedGK.RationalRepresentations.Points

/-! The compact Levi, the two projections and their common Levi algebra. -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (hr : IsLinearlyReductive.{0} B)

local notation "R" => restrictedPresentation Q hr
local notation "L" => leviPresentation Q hr

/-- Projection of the positive parabolic onto its Levi factor. -/
def positiveProjection : (parabolicStable Q hr).Projection (leviStable Q hr) where
  le := Q.levi_le_parabolic
  π := Q.projection
  retraction := Q.projection_levis
  equivariant k x := by
    let f := Q.projection.toLinearMap
    have e := atPoint_natural ((R).point k) f Q.projection_rational x
    exact (congrArg Q.projection
      (LinearMap.congr_fun ((parabolicPresentation Q hr).adjoint k) x).symm).trans
      (e.symm.trans (LinearMap.congr_fun ((L).adjoint k) (Q.projection x)))

/-- The opposite projection has the same restriction to the Levi factor. -/
def negativeProjection : (oppositeStable Q hr).Projection (leviStable Q hr) where
  le := show Q.l.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_left
  π := Q.oppositeLeviProjection
  retraction := Q.oppositeLeviProjection_levi
  equivariant k x := by
    let f := Q.oppositeLeviProjection.toLinearMap
    have e := atPoint_natural ((R).point k) f Q.oppositeLeviProjection_rational x
    exact (congrArg Q.oppositeLeviProjection
      (LinearMap.congr_fun ((oppositePresentation Q hr).adjoint k) x).symm).trans
      (e.symm.trans (LinearMap.congr_fun ((L).adjoint k) (Q.oppositeLeviProjection x)))

theorem opposed : HarishChandraPair.Opposed (positiveProjection Q hr) (negativeProjection Q hr) where
  intersection := by
    have hl : Q.l.toSubmodule ≤ Q.q.toSubmodule := Q.levi_le_parabolic
    suffices Q.q.toSubmodule ⊓ (Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule) =
        Q.l.toSubmodule from LieSubalgebra.toSubmodule_injective this
    rw [inf_comm, sup_inf_assoc_of_le _ hl, inf_comm,
      Q.isCompl_parabolic_oppositeRadical.inf_eq_bot, sup_bot_eq]
  sum := by
    change Q.q.toSubmodule ⊔ (Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule) = ⊤
    have hl : Q.l.toSubmodule ≤ Q.q.toSubmodule := Q.levi_le_parabolic
    rw [← sup_assoc, sup_eq_left.mpr hl, Q.isCompl_parabolic_oppositeRadical.sup_eq_top]

/-- The abstract kernel defining the positive determinant is the specified nilradical. -/
theorem positiveProjection_kernel (X : Q.q) :
    (positiveProjection Q hr).π X = 0 ↔ (X : ℂ ⊗[ℝ] g₀) ∈ Q.u :=
  Q.projection_kernel X

end ClassicalFPP.ABPTV
