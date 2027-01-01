import Upq.GridEvaluation

/-! # Separation of defining and dual variables in the first degree -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

variable {η : Dominant r s} {f : Poly p q r s} {m : Expo p q r s}

theorem upper_weight (h : Upper η f) (hm : m ∈ f.support) (j : Index r s) :
    offset p q η j = colWeight m j := by
  have he := congrArg (coeff m) (h j j (by cases j <;> exact le_rfl))
  rw [if_pos rfl,coeff_col,coeff_smul,smul_eq_mul] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ (mem_support_iff.mp hm) he.symm)

theorem first_degree_column (h : f ∈ lowest p q η) (hm : m ∈ f.support)
    (j : Index r s) : |offset p q η j| = ∑ i, (m (i,j) : ℝ) := by
  obtain ⟨hd,hu⟩ := (lowest_iff _ _).mp h
  have hl : ∀ k ∈ univ, |offset p q η k| ≤ ∑ i, (m (i,k) : ℝ) := by
    intro k _
    rw [upper_weight hu hm k]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl ?_)
    intro i _
    unfold signedCount
    split <;> simp
  exact (sum_eq_sum_iff_of_le hl).mp (by rw [col_degree,hd m hm]; rfl) j (mem_univ _)

theorem defining_variable (h : f ∈ lowest p q η) (hm : m ∈ f.support)
    {i : Index p q} {j : Index r s} (hn : m (i,j) ≠ 0) (hs : sign i = sign j) :
    0 < offset p q η j := by
  by_contra! ho
  have e := first_degree_column h hm j
  rw [abs_of_nonpos ho,upper_weight h.2 hm,colWeight,← sum_neg_distrib] at e
  have hl : ∀ k ∈ univ, -signedCount k j (m (k,j)) ≤ (m (k,j) : ℝ) := by
    intro k _
    unfold signedCount
    split <;> simp
  have he := (sum_eq_sum_iff_of_le hl).mp e i (mem_univ _)
  rw [signedCount,if_pos hs] at he
  linarith [show 0 < (m (i,j) : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn]

theorem dual_variable (h : f ∈ lowest p q η) (hm : m ∈ f.support)
    {i : Index p q} {j : Index r s} (hn : m (i,j) ≠ 0) (hs : sign i ≠ sign j) :
    offset p q η j < 0 := by
  by_contra! ho
  have e := first_degree_column h hm j
  rw [abs_of_nonneg ho,upper_weight h.2 hm,colWeight] at e
  have hl : ∀ k ∈ univ, signedCount k j (m (k,j)) ≤ (m (k,j) : ℝ) := by
    intro k _
    unfold signedCount
    split <;> simp
  have he := (sum_eq_sum_iff_of_le hl).mp e i (mem_univ _)
  rw [signedCount,if_neg hs] at he
  linarith [show 0 < (m (i,j) : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn]

end Upq.Oscillator.Grid
end
