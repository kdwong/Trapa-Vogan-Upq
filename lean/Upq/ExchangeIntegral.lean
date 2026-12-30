import Upq.RisingConvolution
import Upq.ExchangeScalar
import Mathlib.Data.Nat.Choose.Basic

/-! # Normalization of the adjacent transposition

After the beta integral, clear the common factor of the extremal
coefficient. The resulting equality involves only finite products,
including at a zero of the numerator. -/

noncomputable section
open Finset
namespace Upq.Angular

theorem rising_neg_int (m i : ℕ) :
    rising (-(m : ℝ)) i = (-1 : ℝ)^i * (i.factorial : ℝ) * m.choose i := by
  have he (m i : ℕ) : rising (-(m : ℝ)) i = (-1 : ℝ)^i * (m.descFactorial i : ℝ) := by
    induction i generalizing m with
    | zero => simp
    | succ i ih =>
      cases m with
      | zero => rw [rising_succ,Nat.zero_descFactorial_succ]; simp
      | succ m =>
        rw [rising_succ,Nat.succ_descFactorial_succ,show -((↑(m+1) : ℝ)) + 1 = -m by
          push_cast; ring,ih,pow_succ]
        push_cast
        ring
  rw [he,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_assoc]

def betaSum (d l : ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ range (l+1), (-1 : ℝ)^a * l.choose a * (d+l).choose a *
    a.factorial * rising (x + d/2) (l-a)

theorem betaSum_eq (d l : ℕ) (x : ℝ) : betaSum d l x = rising (x - d/2 - l) l := by
  rw [show x - d/2 - l = -((↑(d+l) : ℝ)) + (x+d/2) by push_cast; ring,
    ← rising_convolution]
  apply sum_congr rfl
  intro i _
  rw [rising_neg_int]
  ring

theorem betaSum_product (d l : ℕ) (x : ℝ) :
    betaSum d l x = ∏ i ∈ range l, (x - d/2 - (i+1)) := by
  rw [betaSum_eq,rising,← prod_range_reflect (fun i : ℕ ↦ x - d/2 - (i+1))]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  ring

theorem rising_pos {z : ℝ} (hz : 0 < z) (l : ℕ) : 0 < rising z l :=
  prod_pos (fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i])

theorem beta_normalize (d l : ℕ) {x y : ℝ} (hx : 0 ≤ x)
    (h : y * rising (x + d/2 + 1) l = betaSum d l x) : y = scalar d l x := by
  have hd : 0 < rising (x + d/2 + 1) l :=
    rising_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) _
  have he : rising (x + d/2 + 1) l = ∏ i ∈ range l, (x + d/2 + (i+1)) := by
    apply prod_congr rfl
    intro i _
    ring
  rw [scalar,prod_div_distrib,← he,← betaSum_product]
  exact (eq_div_iff hd.ne').mpr h

end Upq.Angular
