import Upq.GridAdjoints

/-! # Diagonal terms in the mixed Casimir operator -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

def count (t : Prop) (i : Index p q) (m : Expo p q r s) :=
  ∑ a, if sign i = sign a ↔ t then m (i,a) else 0

theorem first_coeff (t : Prop) (i : Index p q) (f : Poly p q r s) (m) :
    coeff m (first r s t i i f) = (count t i m : ℂ) * coeff m f := by
  rw [first,fields_sum,coeff_sum,count,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro a _
  split
  · exact coeff_move f (i,a) m
  · simp

theorem count_sub (i : Index p q) (m : Expo p q r s) :
    rowWeight m i = (count True i m:ℝ) - count False i m := by
  simp only [rowWeight,count,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ by by_cases he : sign i = sign a <;> simp [signedCount,he]

theorem count_add (i : Index p q) (m : Expo p q r s) :
    (count True i m:ℝ) + count False i m = ∑ a, (m (i,a):ℝ) := by
  simp only [count,Nat.cast_sum,← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ by by_cases he : sign i = sign a <;> simp [he]

def mixedTerm (i j : Index p q) (f : Poly p q r s) :=
  (fischer f (first r s True i j (first r s False i j f))).re

theorem mixed_diagonal (i : Index p q) (f : Poly p q r s) :
    mixedTerm i i f = ∑ m ∈ f.support,
      ((count True i m * count False i m : ℕ) : ℝ) *
        (((∏ a, (m a).factorial : ℕ) : ℝ) * Complex.normSq (coeff m f)) := by
  rw [mixedTerm,fischer_sum]
  apply sum_congr rfl
  intro m _
  rw [first_coeff,first_coeff,← weight_re,← Complex.re_ofReal_mul,Complex.ofReal_natCast,
    Nat.cast_mul]
  congr 1
  ring

theorem mixed_diagonal_pos (i : Index p q) (f : Poly p q r s) :
    0 ≤ mixedTerm i i f := by
  rw [mixed_diagonal]
  exact sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))

theorem disjoint_counts (i : Index p q) {f : Poly p q r s}
    (h : mixedTerm i i f = 0) {m} (hm : m ∈ f.support) :
    |rowWeight m i| = ∑ a, (m (i,a):ℝ) := by
  rw [mixed_diagonal] at h
  have he := (sum_eq_zero_iff_of_nonneg (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)))).mp h m hm
  have hp : 0 < ((∏ a, (m a).factorial : ℕ) : ℝ) * Complex.normSq (coeff m f) :=
    mul_pos (by positivity) (Complex.normSq_pos.mpr (mem_support_iff.mp hm))
  have hn : count True i m * count False i m = 0 := by
    exact_mod_cast (mul_eq_zero.mp he).resolve_right hp.ne'
  rw [count_sub,← count_add]
  rcases mul_eq_zero.mp hn with ha|ha <;> simp [ha]

end Upq.Oscillator.Grid
end
