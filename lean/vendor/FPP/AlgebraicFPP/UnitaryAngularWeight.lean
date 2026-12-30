import ClassicalFPP.UnitaryBlockInduction
import AlgebraicFPP.Symplectic.WeightedTrace

/-! Compact characters on the block Levi before cohomological induction. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.UnitaryBlockDatum
open PolarRestriction

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The two rows have opposite parallelogram adjustments and the same
central coordinate. The radical shift belongs to the subsequent induction. -/
def angularWeight : Fin p ⊕ Fin q → ℝ :=
  Sum.elim (fun i ↦ d.leviContent (d.topBlock i) + (d.block (d.topBlock i)).orientationOffset)
    (fun i ↦ d.leviContent (d.bottomBlock i) - (d.block (d.bottomBlock i)).orientationOffset)

/-- Differential of the scalar compact character with the common
determinant translation removed. -/
def angularTrace (u : ℝ) : UnitaryMatrixLie p q →ₗ[ℂ] ℂ :=
  weightedTrace (fun i ↦ (d.angularWeight (finSumFinEquiv.symm i) : ℂ) - (u : ℂ))

theorem angularWeight_top (i : Fin p) :
    d.angularWeight (.inl i) + d.noncompactShift true (d.topBlock i) =
      d.lowestWeight.top i := rfl

theorem angularWeight_bottom (i : Fin q) :
    d.angularWeight (.inr i) + d.noncompactShift false (d.bottomBlock i) =
      d.lowestWeight.bottom i := rfl

theorem angularTrace_translate (u : ℝ) (x : UnitaryMatrixLie p q) :
    d.angularTrace u x = d.angularTrace 0 x - (u : ℂ) * x.trace := by
  simp [angularTrace,weightedTrace,Matrix.trace,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]

end ClassicalFPP.UnitaryBlockDatum
