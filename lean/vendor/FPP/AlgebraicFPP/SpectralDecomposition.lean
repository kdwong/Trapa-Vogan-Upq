import AlgebraicFPP.SpectralPrincipalRestriction

/-! Rows and upper subsets of a linearly ordered block decomposition. -/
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
variable {κ : Type} [Fintype κ] [LinearOrder κ]

structure Decomposition (I κ : Type) where
  grade : I → κ
  row : I → Bool

namespace Decomposition
variable (D : Decomposition I κ)

def block (k : κ) : Finset I := univ.filter fun i ↦ D.grade i = k

def rowSet (k : κ) (r : Bool) : Finset I :=
  (D.block k).filter fun i ↦ D.row i = r

def above (k : κ) : Finset I := univ.filter fun i ↦ k < D.grade i

def piece (k : κ) : Cut I where
  axes := D.block k
  high := D.above k
  disjoint := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hj).2.ne ((mem_filter.mp hi).2.symm)

def through (k : κ) : Cut I where
  axes := univ.filter fun i ↦ D.grade i ≤ k
  high := D.above k
  disjoint := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hj).2.not_ge (mem_filter.mp hi).2

@[simp] theorem mem_block {i : I} {k : κ} : i ∈ D.block k ↔ D.grade i = k := by simp [block]
@[simp] theorem mem_above {i : I} {k : κ} : i ∈ D.above k ↔ k < D.grade i := by simp [above]
@[simp] theorem mem_row {i : I} {k : κ} {r : Bool} :
    i ∈ D.rowSet k r ↔ D.grade i = k ∧ D.row i = r := by simp [rowSet]
@[simp] theorem mem_through {i : I} {k : κ} :
    i ∈ (D.through k).axes ↔ D.grade i ≤ k := by simp [through]
@[simp] theorem mem_piece {i : I} {k : κ} :
    i ∈ (D.piece k).axes ↔ D.grade i = k := D.mem_block

theorem row_piece (k : κ) (r : Bool) : D.rowSet k r ⊆ (D.piece k).axes :=
  filter_subset _ _

theorem row_through {k b : κ} (h : k ≤ b) (r : Bool) :
    D.rowSet k r ⊆ (D.through b).axes := by
  intro i hi
  rw [mem_through,(D.mem_row.mp hi).1]
  exact h

theorem sum_block {W : Type} [AddCommMonoid W] (k : κ) (f : I → W) :
    (∑ i ∈ D.block k, f i) = (∑ i ∈ D.rowSet k false, f i) +
      ∑ i ∈ D.rowSet k true, f i := by
  have he := sum_filter_add_sum_filter_not (D.block k) (fun i ↦ D.row i = false) f
  simpa [rowSet] using he.symm

theorem sum_above {W : Type} [AddCommMonoid W] (k : κ) (f : I → W) :
    (∑ i ∈ D.above k, f i) = ∑ l with k < l, ∑ i ∈ D.block l, f i := by
  have e := sum_fiberwise_of_maps_to (s := D.above k)
    (t := univ.filter fun l ↦ k < l) (g := D.grade)
    (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,D.mem_above.mp hi⟩) f
  rw [← e]
  refine sum_congr rfl fun l hl ↦ ?_
  have he : (D.above k).filter (fun i ↦ D.grade i = l) = D.block l := by
    ext i
    simp only [mem_filter,mem_above,mem_block]
    exact and_iff_right_of_imp fun h ↦ by rw [h]; exact (mem_filter.mp hl).2
  rw [he]

end Decomposition

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
