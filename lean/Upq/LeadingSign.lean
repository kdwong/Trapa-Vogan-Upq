import Upq.RatioLimit

/-! # The sign of the first nonzero coefficient of an endpoint quotient -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Multiset

def leadingRatio (D : Rows) (s : ℤ) : ℝ :=
  residual (endpoints D) (s-1) 0 / residual (endpoints D) s 0

theorem one_endpoint_sign (s k : ℤ) :
    0 < (-1:ℝ)^(if s = k then 1 else 0 : ℕ) *
      ((if s-1 = k then 1 else ((s-1:ℤ) : ℝ)+0-k) /
        (if s = k then 1 else (s:ℝ)+0-k)) := by
  by_cases h : s = k
  · subst k
    simp [show s-1 ≠ s by omega]
  rw [if_neg h,if_neg h,pow_zero,one_mul,add_zero,add_zero]
  by_cases h' : s-1 = k
  · rw [if_pos h']
    exact div_pos zero_lt_one (sub_pos.mpr (by exact_mod_cast (show k < s by omega)))
  rw [if_neg h']
  rcases lt_or_gt_of_ne h with e|e
  · exact div_pos_of_neg_of_neg
      (sub_neg.mpr (by exact_mod_cast (show s-1 < k by omega)))
      (sub_neg.mpr (by exact_mod_cast e))
  exact div_pos (sub_pos.mpr (by exact_mod_cast (show k < s-1 by omega)))
    (sub_pos.mpr (by exact_mod_cast e))

theorem signed_residual (E : Multiset ℤ) (s : ℤ) :
    0 < (-1:ℝ)^E.count s * (residual E (s-1) 0 / residual E s 0) := by
  induction E using Multiset.induction_on with
  | empty => simp [residual]
  | cons k E ih =>
    simp only [residual,map_cons,prod_cons,count_cons,pow_add] at ih ⊢
    rw [← div_mul_div_comm,mul_comm ((-1:ℝ)^E.count s),mul_mul_mul_comm]
    exact mul_pos (one_endpoint_sign s k) ih

theorem leading_sign (D : Rows) (s : ℤ) :
    0 < (-1:ℝ)^occurrences D s * leadingRatio D s := by
  rw [← count_endpoints]
  exact signed_residual _ _

theorem odd_of_nonpositive {D : Rows} {s : ℤ} (h : leadingRatio D s ≤ 0) :
    Odd (occurrences D s) := by
  rcases Nat.even_or_odd (occurrences D s) with he|ho
  · have hh := leading_sign D s
    rw [he.neg_one_pow,one_mul] at hh
    exact False.elim (hh.not_ge h)
  · exact ho

theorem even_of_nonnegative {D : Rows} {s : ℤ} (h : 0 ≤ leadingRatio D s) :
    Even (occurrences D s) := by
  rcases Nat.even_or_odd (occurrences D s) with he|ho
  · exact he
  · have hh := leading_sign D s
    rw [ho.neg_one_pow,neg_one_mul] at hh
    linarith

end Upq.Angular
