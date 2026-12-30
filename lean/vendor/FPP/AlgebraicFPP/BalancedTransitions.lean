import AlgebraicFPP.BalancedTriangular

/-! The product of the two row transitions and its scalar equation. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- First and second transitions of the two rows of equal length.
The offset is zero for the inward direction of a parallelogram
and one half for either direction of a rectangle. -/
def first (x : ι → ℝ) (a : ℝ) : Module.End ℝ (ι → ℝ) :=
  triangular x + (a - 1) • LinearMap.id + total.smulRight (1 : ι → ℝ)

def second (x : ι → ℝ) (a : ℝ) : Module.End ℝ (ι → ℝ) :=
  triangular x - a • LinearMap.id

def step (x : ι → ℝ) (a : ℝ) : Module.End ℝ (ι → ℝ) :=
  (second x a).comp (first x a)

def equation (x : ι → ℝ) (a s : ℝ) : Module.End ℝ (ι → ℝ) :=
  ((s - a) * (s + a - 1)) • LinearMap.id - step x a

def column (x : ι → ℝ) (a s : ℝ) (v : ι → ℝ) : ι → ℝ :=
  first x a v + (s - a) • v

theorem equation_apply (x v : ι → ℝ) (a s : ℝ) :
    equation x a s v = ((s - a) * (s + a - 1)) • v - step x a v := rfl

theorem equation_symm (x : ι → ℝ) (a s : ℝ) :
    equation x a (1 - s) = equation x a s := by
  unfold equation
  rw [show (1 - s - a) * (1 - s + a - 1) = (s - a) * (s + a - 1) by ring]

theorem column_equation (x v : ι → ℝ) (a s : ℝ) :
    s • column x a s v - triangular x (column x a s v) =
      equation x a s v + ((s - a) * total v) • (1 : ι → ℝ) := by
  simp only [column,equation,step,second,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,LinearMap.comp_apply,map_add,map_smul]
  have he : first x a v =
      triangular x v + (a - 1) • v + total v • (1 : ι → ℝ) := rfl
  rw [he,map_add,map_add,map_smul,map_smul]
  module

theorem column_difference (x v : ι → ℝ) (a s : ℝ) :
    column x a s v - column x a (1 - s) v = (2*s - 1) • v := by
  unfold column
  module

theorem row_column (x v : ι → ℝ) (a s : ℝ) :
    delta x s * total (column x a s v) =
      row x s (equation x a s v) + (s - a) * total v * (delta x s - numerator x s) := by
  rw [← row_identity, column_equation,map_add,map_smul,row_one,smul_eq_mul]

end BalancedTrace

end ClassicalFPP
