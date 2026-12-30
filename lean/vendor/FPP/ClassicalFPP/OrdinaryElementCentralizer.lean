import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.AdjointAction.Basic

/-! The centralizer of a grading element. -/
noncomputable section
open LieAlgebra
namespace ClassicalFPP.OrdinaryInduction.SRV
set_option autoImplicit false
universe u

/-- The actual Lie centralizer of one specified element. -/
def elementCentralizer {g : Type u} [LieRing g] [LieAlgebra ℂ g] (x : g) :
    LieSubalgebra ℂ g where
  __ := (LieAlgebra.ad ℂ g x).ker
  lie_mem' := by
    intro y z hy hz
    change ⁅x, ⁅y, z⁆⁆ = 0
    change ⁅x, y⁆ = 0 at hy
    change ⁅x, z⁆ = 0 at hz
    rw [leibniz_lie, hy, hz, zero_lie, lie_zero, add_zero]

end ClassicalFPP.OrdinaryInduction.SRV
