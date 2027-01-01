import Mathlib.Analysis.CStarAlgebra.Matrix
import Upq.GaussianRecurrence

/-! # A bound independent of the unitary matrix -/

noncomputable section
open Finset MvPolynomial
namespace Upq.Oscillator.Gaussian
variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)

omit [Fintype ι] [DecidableEq ι] in
theorem positive_index {k : ι →₀ ℕ} (h : k ≠ 0) : ∃ i, k i ≠ 0 := by
  by_contra! ht
  exact h (Finsupp.ext ht)

theorem bound (hu : S ∈ Matrix.unitaryGroup ι ℂ) (hs : S.IsSymm) (k : ι →₀ ℕ) :
    ‖moment S k‖ ≤ (k.degree.factorial:ℝ) := by
  induction k using WellFounded.induction (measure (Finsupp.degree (σ := ι) (R := ℕ))).wf with
  | h k ih =>
    by_cases he : k = 0
    · simp [he,start]
    obtain ⟨i,hi⟩ := positive_index he
    let m := k - Finsupp.single i 1
    have hd : m.degree + 1 = k.degree := drop_degree k i hi
    have he : m + Finsupp.single i 1 = k := reduce k i hi
    rw [← he,recurrence S hs,map_add,Finsupp.degree_single,Nat.factorial_succ,Nat.cast_mul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, (m j:ℝ) * m.degree.factorial := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [norm_mul,norm_mul,Complex.norm_natCast]
        by_cases hj : m j = 0
        · simp [hj]
        have hd' := drop_degree m j hj
        have h₁ := ih (m - Finsupp.single j 1) (show
            (m - Finsupp.single j 1).degree < k.degree by omega)
        apply mul_le_mul _ _ (norm_nonneg _) (Nat.cast_nonneg _)
        · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (entry_norm_bound_of_unitary hu i j)
        exact h₁.trans (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      _ ≤ _ := by
        have hsum : ∑ j, m j = m.degree :=
          (Finsupp.sum_fintype m (fun _ r ↦ r) (fun _ ↦ rfl)).symm
        rw [← sum_mul,← Nat.cast_sum,hsum]
        gcongr
        omega

end Upq.Oscillator.Gaussian
end
