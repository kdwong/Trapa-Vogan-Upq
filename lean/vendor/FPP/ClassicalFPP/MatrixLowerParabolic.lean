import ClassicalFPP.SectionFourMatrixHighestCoefficient

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem matrixDiagonal_le_lower : matrixDiagonalLie n ≤ matrixLowerLie n := by
  intro X hX
  exact (matrixLowerLie_mem_iff n X).mpr fun _ _ hij ↦ hX hij.ne

theorem matrixLowerStrict_le_lower : matrixLowerStrictLie n ≤ matrixLowerLie n := by
  intro X hX
  exact (matrixLowerLie_mem_iff n X).mpr fun i j hij ↦ hX i j hij.le

end ClassicalFPP.SectionFour
