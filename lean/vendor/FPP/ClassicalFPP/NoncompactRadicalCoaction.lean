import ClassicalFPP.NoncompactRadicalRepresentation
import ClassicalFPP.CompactRadicalKillingDuality

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "C" => P.k.comap Q.u.incl
local notation "cC" => Q.compactRadicalComodule hC hB
local notation "cV" => Q.noncompactRadicalCoaction hC hB

/-- The compact determinant factors cancel, leaving exactly the noncompact radical determinant. -/
theorem radical_det_mul_compactOpposite_det (p : B →ₐ[ℂ] ℂ) :
    (atPoint p Q.radicalCoaction).det *
      (atPoint p (Q.compactOppositeRadicalCoaction hC hB)).det = (atPoint p (cV)).det := by
  rw [Q.radical_det_eq_compact_mul_noncompact hC hB]
  calc
    _ = ((atPoint p (cC)).det *
        (atPoint p (Q.compactOppositeRadicalCoaction hC hB)).det) * (atPoint p (cV)).det := by ring
    _ = _ := by rw [Q.compactRadical_det_mul_opposite_det_atPoint hC hB, one_mul]

end ClassicalFPP.ProperThetaStableParabolic
