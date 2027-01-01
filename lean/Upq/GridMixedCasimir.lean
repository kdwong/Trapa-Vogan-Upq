import Upq.GridCounts

/-! # Positive mixed Casimir on the space of highest vectors -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

def upperRows (r s : ℕ) (w : Index p q → ℝ) : Submodule ℂ (Poly p q r s) where
  carrier := {f | ∀ i j, Precedes i j → row i j f = (if i = j then (w i : ℂ) else 0) • f}
  zero_mem' := by
    intro i j h
    rw [row_decomposition _ _ (same_row h)]
    simp
  add_mem' := by
    intro f k hf hk i j h
    rw [row_decomposition _ _ (same_row h),map_add,map_add,add_sub_add_comm,
      ← row_decomposition _ _ (same_row h),← row_decomposition _ _ (same_row h),
      hf i j h,hk i j h,smul_add]
  smul_mem' := by
    intro c f hf i j h
    rw [row_decomposition _ _ (same_row h),Derivation.map_smul,Derivation.map_smul,← smul_sub,
      ← row_decomposition _ _ (same_row h),hf i j h,smul_comm]

variable {w : Index p q → ℝ} {f : Poly p q r s}

theorem row_weight (hf : f ∈ upperRows r s w) {m} (hm : m ∈ f.support) (i) :
    rowWeight m i = w i := by
  have e := congrArg (coeff m) (hf i i (by cases i <;> exact le_rfl))
  rw [coeff_row,if_pos rfl,coeff_smul,smul_eq_mul] at e
  exact Complex.ofReal_injective (mul_right_cancel₀ (mem_support_iff.mp hm) e)

theorem mixed_pos (hf : f ∈ upperRows r s w) (i j) (h : sign i = sign j) :
    0 ≤ mixedTerm i j f := by
  have he (k l) (hkl : Precedes k l) (hn : k ≠ l) :
      first r s True k l f = first r s False l k f := by
    have hk := hf k l hkl
    rw [row_decomposition _ _ (same_row hkl),if_neg hn,zero_smul] at hk
    exact sub_eq_zero.mp hk
  by_cases hn : i = j
  · subst j
    exact mixed_diagonal_pos _ _
  have ht : Precedes i j ∨ Precedes j i := by
    rcases i with a|a <;> rcases j with b|b
    · exact le_total a b
    · norm_num [sign] at h
    · norm_num [sign] at h
    · exact le_total a b
  unfold mixedTerm
  rcases ht with ht|ht
  · rw [row_commute _ _ _ _ h h,← adjoint_first j i h.symm,he i j ht hn]
    exact fischer_nonneg _
  · rw [← adjoint_first j i h.symm,he j i ht (Ne.symm hn)]
    exact fischer_nonneg _

theorem harmonic_degree (hf : f ∈ upperRows r s w)
    (he : ∑ i, ∑ j, (if sign i = sign j then mixedTerm i j f else 0) = 0) :
    Homogeneous (∑ i, |w i|) f := by
  have hp (i j) : 0 ≤ (if sign i = sign j then mixedTerm i j f else 0) := by
    split
    · exact mixed_pos hf _ _ ‹_›
    · exact le_rfl
  have hh (i) : mixedTerm i i f = 0 := by
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg fun j _ ↦ hp i j)).mp he i (mem_univ _)
    simpa using (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hp i j)).mp hi i (mem_univ _)
  intro m hm
  change ((m.sum (fun _ k ↦ k) : ℕ):ℝ) = _
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type]
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← row_weight hf hm,disjoint_counts i (hh i) hm]

end Upq.Oscillator.Grid
end
