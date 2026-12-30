import Upq.Exchange
import Mathlib.Tactic.FieldSimp

/-! # Regularity of the rank-one normalization -/

namespace Upq.Angular
variable (d l : ℕ) {x : ℝ}

theorem denominator_pos (hx : 0 ≤ x) : 0 < x + d/2 + (l+1) := by
  linarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) l]

theorem scalar_one (hx : 0 ≤ x) :
    scalar d 1 x = 1 - (d+2) / (x+d/2+1) := by
  rw [scalar_succ,scalar_zero,Nat.cast_zero,zero_add,one_mul]
  have h : 0 < x+d/2+1 := by simpa using denominator_pos d 0 hx
  field_simp
  ring

theorem scalar_at_zero : scalar d l 0 = (-1 : ℝ)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hn : 0 < (0 : ℝ)+d/2+(l+1) := denominator_pos d l le_rfl
    rw [scalar_succ,ih,pow_succ]
    congr 1
    apply (div_eq_iff hn.ne').mpr
    ring

theorem scalar_inverse (h : ∀ j < l, x ≠ (d : ℝ)/2 + (j+1) ∧ x ≠ -(d/2 + (j+1))) :
    scalar d l x * scalar d l (-x) = 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hk := h l (Nat.lt_succ_self _)
    have h₁ : x+d/2+(l+1) ≠ 0 := by intro hz; apply hk.2; linarith
    have h₂ : -x+d/2+(l+1) ≠ 0 := by intro hz; apply hk.1; linarith
    rw [scalar_succ,scalar_succ,mul_mul_mul_comm,ih
      (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),one_mul]
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero h₁ h₂)]
    ring

end Upq.Angular
