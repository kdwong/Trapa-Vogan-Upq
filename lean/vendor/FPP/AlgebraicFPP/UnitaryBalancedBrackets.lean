import AlgebraicFPP.UnitaryPairedAxes

/-! The definite matrix units and the abelian off-diagonal Lie algebra. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
namespace PairedAxes
variable (a : PairedAxes I J) {s : ℂ}

theorem diagonal_trace (hs : s*s = 1) (i j : I) :
    (a.unit s s i j).trace = if i = j then 1 else 0 := by
  rw [a.unit_trace,hs]
  norm_num

theorem lower_commute (hs : s*s = 1) (i j k l : I) :
    ⁅a.unit (-s) s i j,a.unit (-s) s k l⁆ = 0 := by
  rw [Ring.lie_def,a.unit_mul,a.unit_mul]
  simp [mul_neg,hs]

theorem right_bracket (hs : s*s = 1) (i j k l : I) :
    ⁅a.unit s s i j,a.unit (-s) s k l⁆ =
      if l = i then -a.unit (-s) s k j else 0 := by
  rw [Ring.lie_def,a.unit_mul,a.unit_mul]
  by_cases e : l = i <;> norm_num [mul_neg,hs,e]

theorem left_bracket (hs : s*s = 1) (i j k l : I) :
    ⁅a.unit (-s) (-s) i j,a.unit (-s) s k l⁆ =
      if k = j then a.unit (-s) s i l else 0 := by
  rw [Ring.lie_def,a.unit_mul,a.unit_mul]
  by_cases e : j = k
  · subst k
    norm_num [neg_mul_neg,mul_neg,hs]
  norm_num [neg_mul_neg,mul_neg,hs,e,Ne.symm e]

/-- Adding and subtracting the two compact matrix units gives
the two symmetric combinations of the split matrix units. -/
theorem diagonal_sum (hs : s*s = 1) (i j : I) :
    a.unit s s i j + a.unit (-s) (-s) i j =
      Matrix.single (a.first i) (a.first j) 1 + Matrix.single (a.last i) (a.last j) 1 := by
  rw [a.unit_expansion,a.unit_expansion,neg_mul_neg,hs]
  module

theorem diagonal_difference (hs : s*s = 1) (i j : I) :
    s • (a.unit s s i j - a.unit (-s) (-s) i j) =
      Matrix.single (a.first i) (a.last j) 1 + Matrix.single (a.last i) (a.first j) 1 := by
  have h : a.unit s s i j - a.unit (-s) (-s) i j =
      s • (Matrix.single (a.first i) (a.last j) (1:ℂ) +
        Matrix.single (a.last i) (a.first j) 1) := by
    rw [a.unit_expansion,a.unit_expansion,neg_mul_neg,hs]
    module
  rw [h,smul_smul,hs,one_smul]

end PairedAxes

end UnitaryDeterminant

end ClassicalFPP
