import Upq.Datum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 2. The shifted norm on each compact row -/

noncomputable section
open ClassicalFPP
namespace Upq

variable {n p q : ℕ}

/-- The squared length of a row translated by twice its compact half-sum. -/
def rowNorm (a : Fin n → ℝ) : ℝ :=
  ∑ i, (a i + (n : ℝ) - 1 - 2 * (i.val : ℝ)) ^ 2

theorem cost_eq (τ : UnitaryWeight p q) :
    τ.cost = rowNorm τ.top + rowNorm τ.bottom := rfl

/-- The exact change of norm under a transfer from position i to position j. -/
theorem rowNorm_move (a : Fin n → ℝ) {i j : Fin n} (hne : i ≠ j) :
    rowNorm (move a j i) - rowNorm a =
      2 * (a j - a i) - 4 * ((j.val : ℝ) - (i.val : ℝ)) + 2 := by
  let b := fun k : Fin n ↦ a k + (n : ℝ) - 1 - 2 * (k.val : ℝ)
  have h (k : Fin n) :
      (move a j i k + (n : ℝ) - 1 - 2 * (k.val : ℝ)) ^ 2 -
          (a k + (n : ℝ) - 1 - 2 * (k.val : ℝ)) ^ 2 =
        (if k = i then 1 - 2 * b i else 0) + (if k = j then 1 + 2 * b j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [move, b, hne]
      ring
    by_cases hj : k = j
    · subst k
      simp [move, b, hne.symm]
      ring
    simp [move, hi, hj]
  unfold rowNorm
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ ↦ h k), Finset.sum_add_distrib]
  simp [b]
  ring

theorem rowNorm_decreases {a : Fin n → ℝ} (ha : Antitone a) {i j : Fin n} (hij : i < j) :
    rowNorm (move a j i) < rowNorm a := by
  have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (show i.val < j.val from hij)
  linarith [rowNorm_move a hij.ne, ha hij.le]

theorem upper_decreases (τ : Dominant p q) {i j : Fin p} (hij : i < j) :
    (upper τ.val j i).cost < τ.val.cost :=
  add_lt_add_left (rowNorm_decreases τ.property.1 hij) _

theorem lower_decreases (τ : Dominant p q) {i j : Fin q} (hij : i < j) :
    (lower τ.val j i).cost < τ.val.cost :=
  add_lt_add_right (rowNorm_decreases τ.property.2.1 hij) _

namespace Datum

theorem no_upper_negative_root (D : Datum) {μ : D.Weight}
    {i j : Fin D.p} (hij : i < j) (he : μ.val = upper D.τ.val j i) :
    ¬ D.G.Occurs D.X μ := by
  intro ho
  have h := D.lowest.2 μ ho
  rw [he] at h
  exact (upper_decreases D.τ hij).not_ge h

theorem no_lower_negative_root (D : Datum) {μ : D.Weight}
    {i j : Fin D.q} (hij : i < j) (he : μ.val = lower D.τ.val j i) :
    ¬ D.G.Occurs D.X μ := by
  intro ho
  have h := D.lowest.2 μ ho
  rw [he] at h
  exact (lower_decreases D.τ hij).not_ge h

end Datum
end Upq
