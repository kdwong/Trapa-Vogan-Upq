import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # A binomial convolution for the rank-one integral -/

noncomputable section
open Finset
namespace Upq.Angular

def rising (z : ℝ) (l : ℕ) := ∏ i ∈ range l, (z + i)

@[simp] theorem rising_zero (z : ℝ) : rising z 0 = 1 := prod_range_zero _

theorem rising_succ (z : ℝ) (l : ℕ) : rising z (l+1) = z * rising (z+1) l := by
  rw [rising,prod_range_succ',rising,mul_comm]
  simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : ℝ)]

theorem pascal_sum (l : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (l+2), ((l+1).choose i : ℝ) * f i =
      (∑ i ∈ range (l+1), (l.choose i : ℝ) * f i) +
      ∑ i ∈ range (l+1), (l.choose i : ℝ) * f (i+1) := by
  have h : ∑ i ∈ range (l+1), (l.choose i : ℝ) * f i =
      (∑ i ∈ range (l+1), (l.choose (i+1) : ℝ) * f (i+1)) + f 0 := by
    have hh := sum_range_succ' (fun i ↦ (l.choose i : ℝ) * f i) (l+1)
    rw [sum_range_succ] at hh
    simpa using hh
  rw [sum_range_succ',h]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  ring

theorem rising_convolution (x y : ℝ) (l : ℕ) :
    ∑ i ∈ range (l+1), (l.choose i : ℝ) * (rising x i * rising y (l-i)) =
      rising (x+y) l := by
  induction l generalizing x y with
  | zero => simp
  | succ l ih =>
    rw [pascal_sum,rising_succ (x+y),add_mul]
    rw [show x+y+1 = x+(y+1) by ring]
    have hh := ih (x+1) y
    rw [show x+1+y = x+(y+1) by ring] at hh
    conv_rhs => lhs; rw [← hh]
    conv_rhs => rhs; rw [← ih x (y+1)]
    rw [add_comm (x * _),mul_sum,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [show l+1-i = l-i+1 by have := mem_range.mp hi; omega,rising_succ]
      ring
    · apply sum_congr rfl
      intro i _
      rw [rising_succ,Nat.add_sub_add_right]
      ring

end Upq.Angular
