import Upq.ExchangeSeries

/-! # The finite Vandermonde sum on a compact string -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The terminating Vandermonde identity with positive denominator. -/
theorem vandermonde (l : ℕ) (b c : ℝ) (hc : 0 < c) :
    ∑ k ∈ range (l+1), (l.choose k : ℝ) * ((-1)^k * rising b k / rising c k) =
      rising (c-b) l / rising c l := by
  induction l generalizing b c with
  | zero => simp
  | succ l ih =>
    have h : ∀ k : ℕ, (l.choose k : ℝ) * ((-1 : ℝ)^(k+1) * rising b (k+1) / rising c (k+1)) =
        -(b/c) * (l.choose k * ((-1)^k * rising (b+1) k / rising (c+1) k)) := by
      intro k
      rw [pow_succ,rising_succ,rising_succ c,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,
        mul_inv]
      ring
    rw [pascal_sum,ih b c hc]
    simp only [h,← mul_sum]
    rw [ih _ _ (by positivity),show c+1-(b+1) = c-b by ring,
      show rising (c-b) (l+1) = rising (c-b) l * (c-b+l) from prod_range_succ _ _]
    have h₁ := rising_pos hc l
    have h₂ := rising_pos (show 0 < c+1 by positivity) l
    have hf : c * rising (c+1) l = rising c l * (c+l) := by
      rw [← rising_succ]
      exact prod_range_succ _ _
    rw [rising_succ c]
    field_simp
    linear_combination rising (c-b) l * hf

def stringFactor (d l k : ℕ) : ℝ :=
  l.choose k * (k.factorial : ℝ) * rising (d+l+1) k

theorem stringFactor_zero (d l k : ℕ) (hl : l < k) : stringFactor d l k = 0 := by
  simp [stringFactor,Nat.choose_eq_zero_of_lt hl]

theorem stringFactor_step (d l k : ℕ) :
    stringFactor d l (k+1) =
      ((level d l : ℝ) - k * ((d:ℝ)+k+1)) * stringFactor d l k := by
  by_cases h : k ≤ l
  · have he := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq l k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_succ] at he
    rw [stringFactor,stringFactor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_assoc,he,
      show rising ((d:ℝ)+l+1) (k+1) =
        rising ((d:ℝ)+l+1) k * ((d:ℝ)+l+1+k) from prod_range_succ _ _,level]
    push_cast
    ring
  rw [stringFactor_zero _ _ _ (by omega),stringFactor_zero _ _ k (by omega),mul_zero]

theorem normalized (d l : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ k ∈ range (l+1), factor (t+d/2+1) k * stringFactor d l k = scalar d l t := by
  have hc : 0 < t+d/2+1 := by positivity
  apply beta_normalize d l ht
  rw [betaSum_eq]
  have h := vandermonde l (d+l+1) (t+d/2+1) hc
  rw [show t+d/2+1-((d:ℝ)+l+1) = t-d/2-l by ring,eq_div_iff (rising_pos hc l).ne'] at h
  refine Eq.trans ?_ h
  congr 1
  apply sum_congr rfl
  intro k _
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [factor,stringFactor]
  field_simp

end Transposition
end Upq.Angular
end
