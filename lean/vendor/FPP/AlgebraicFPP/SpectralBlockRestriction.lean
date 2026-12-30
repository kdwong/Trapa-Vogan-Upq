import AlgebraicFPP.SpectralReturnCoefficient

/-! Compression to an interval of matrix indices. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℝ Y]
local notation "EndY" => Module.End ℝ Y
local notation "Mat" => Matrix I I (Module.End ℝ Y)

/-- A subset of the axes of a Levi and the set of all axes strictly
above the chosen interval. The other axes are below the interval. -/
structure Cut (I : Type) where
  axes : Finset I
  high : Finset I
  disjoint : Disjoint axes high

namespace Cut

variable (J : Cut I) (E : Matrix I I (Module.End ℝ Y))

def matrix : Matrix (↥J.axes) (↥J.axes) (EndY) :=
  E.submatrix Subtype.val Subtype.val + (J.high.card : ℝ) • (1 : Matrix (↥J.axes) (↥J.axes) (EndY))

theorem matrix_apply (i j : ↥J.axes) (v : Y) :
    J.matrix E i j v =
      E i j v + (J.high.card : ℝ) • (if i = j then v else 0) := by
  simp only [matrix,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.submatrix_apply,LinearMap.add_apply,LinearMap.smul_apply]
  split_ifs <;> simp

/-- A vector of initial grade with a prescribed trace character on
the higher blocks. -/
structure Initial (t : ℝ[X] →ₗ[ℝ] ℝ) (v : Y) : Prop where
  low : ∀ p : ℝ[X], ∀ k ∉ J.axes, k ∉ J.high → ∀ j ∈ J.axes, aeval E p k j v = 0
  high : ∀ i ∈ J.axes, ∀ k ∈ J.high, E i k v = 0
  trace : ∀ p : ℝ[X], principalTrace E J.high p v = t p • v

variable {J E} {t : ℝ[X] →ₗ[ℝ] ℝ} {v w : Y}

theorem Initial.add (h : J.Initial E t v) (g : J.Initial E t w) :
    J.Initial E t (v+w) where
  low p k hk hk' j hj := by rw [map_add,h.low p k hk hk' j hj,g.low p k hk hk' j hj,add_zero]
  high i hi k hk := by rw [map_add,h.high i hi k hk,g.high i hi k hk,add_zero]
  trace p := by rw [map_add,h.trace,g.trace,smul_add]

theorem Initial.smul (h : J.Initial E t v) (c : ℝ) :
    J.Initial E t (c • v) where
  low p k hk hk' j hj := by rw [map_smul,h.low p k hk hk' j hj,smul_zero]
  high i hi k hk := by rw [map_smul,h.high i hi k hk,smul_zero]
  trace p := by rw [map_smul,h.trace,smul_comm]

theorem initial_zero : J.Initial E t 0 where
  low _ _ _ _ _ _ := map_zero _
  high _ _ _ _ := map_zero _
  trace _ := by rw [map_zero,smul_zero]

theorem initial_sum {α : Type} (s : Finset α) {u : α → Y} (h : ∀ a ∈ s, J.Initial E t (u a)) :
    J.Initial E t (∑ a ∈ s, u a) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact initial_zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb ↦ h b (mem_insert_of_mem hb))

end Cut

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
