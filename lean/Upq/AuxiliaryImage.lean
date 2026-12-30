import Upq.CompactContraction

/-! # The image at a single spectral parameter -/

noncomputable section
open Finset
namespace Upq.Aux
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V}

def atIndex (i : Fin n) (v : V) (k : Fin n) : V := if i = k then v else 0

def fixed (E : Compact.Action p n V) : Submodule ℂ (Fin n → V) where
  carrier := {x | ∀ i, FixedUpper E (x i)}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy i a b := by rw [Pi.add_apply,map_add,hx i a b,hy i a b,add_zero]
  smul_mem' c _ hx i a b := by rw [Pi.smul_apply,map_smul,hx i a b,smul_zero]

def total (M : Entry n V) : Module.End ℂ (Fin n → V) where
  toFun x i := ∑ j, M i j (x j)
  map_add' x y := by ext i; simp [sum_add_distrib]
  map_smul' c x := by ext i; simp [smul_sum]

theorem total_apply (M : Entry n V) (x : Fin n → V) (i : Fin n) :
    total M x i = ∑ j, M i j (x j) := rfl

omit [Module ℂ V] in
theorem sum_at (x : Fin n → V) : (∑ i, atIndex i (x i)) = x := by
  funext j
  simp [Finset.sum_apply,atIndex]

theorem total_at (M : Entry n V) (j : Fin n) (v : V) :
    total M (atIndex j v) = fun i ↦ M i j v := by
  funext i
  rw [total_apply,sum_eq_single j]
  · simp [atIndex]
  · intro k _ hk
    simp [atIndex,Ne.symm hk]
  · simp

theorem at_fixed (i : Fin n) {v : V} (hv : FixedUpper E v) : atIndex i v ∈ fixed E := by
  intro j a b
  unfold atIndex
  split
  · exact hv a b
  · exact map_zero _

/-- The matrix of (31), with its original spectral parameter. -/
abbrev P (E : Compact.Action p n V) (z : ℝ) := quad E (offset p n-z)

def image (E : Compact.Action p n V) (z : ℝ) := (fixed E).map (total (P E z))

theorem fixed_entry (h : TensorPair.MatrixUnits E) (z : ℝ) (i j : Fin n)
    {v : V} (hv : FixedUpper E v) : FixedUpper E (P E z i j v) := by
  intro a b
  rw [P,commutator_eq (quad_upper h _ _ _ _ _),hv,map_zero,LinearMap.zero_apply,add_zero]

theorem total_fixed (h : TensorPair.MatrixUnits E) (z : ℝ) {x : Fin n → V}
    (hx : x ∈ fixed E) : total (P E z) x ∈ fixed E := by
  intro i a b
  rw [total_apply,map_sum]
  exact sum_eq_zero (fun j _ ↦ fixed_entry h z i j (hx j) a b)

end Upq.Aux
