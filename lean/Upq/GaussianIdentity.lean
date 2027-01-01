import Upq.GaussianRecurrence

/-! # The Gaussian kernel at the identity -/

noncomputable section
open Finset MvPolynomial
namespace Upq.Oscillator.Gaussian
variable {ι : Type} [Fintype ι] {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}

def joined (m n : ι → ℕ) : (ι ⊕ ι) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim m n)

theorem left (m n : ι → ℕ) (i : ι) : joined m n (.inl i) = m i := rfl

theorem right (m n : ι → ℕ) (i : ι) : joined m n (.inr i) = n i := rfl

theorem zeros : joined (0 : ι → ℕ) 0 = 0 := by
  ext (_|_) <;> rfl

variable [DecidableEq ι] (hs : S.IsSymm) (he : ∀ i j, S i j = if j = i.swap then 1 else 0)
include hs he

theorem step (k : (ι ⊕ ι) →₀ ℕ) (i) :
    moment S (k + Finsupp.single i 1) = (k i.swap:ℂ) *
      moment S (k - Finsupp.single i.swap 1) := by
  rw [recurrence S hs]
  simp [he,ite_mul]

theorem unbalanced (k : (ι ⊕ ι) →₀ ℕ) (i : ι ⊕ ι) (hi : k i.swap < k i) :
    moment S k = 0 := by
  have hne : i ≠ i.swap := by cases i <;> simp
  induction k using WellFounded.induction (measure Finsupp.degree).wf with
  | h k ih =>
    have hp : k i ≠ 0 := by omega
    let m := k - Finsupp.single i 1
    have h₁ : m i.swap = k i.swap := by simp [m,Finsupp.single_eq_of_ne hne.symm]
    have h₂ : m i = k i - 1 := by simp [m]
    rw [← reduce k i hp,step hs he]
    by_cases h₃ : m i.swap = 0
    · exact mul_eq_zero_of_left (by exact_mod_cast h₃) _
    have hd₁ : m.degree + 1 = k.degree := drop_degree k i hp
    have hd₂ := drop_degree m i.swap h₃
    refine mul_eq_zero_of_right _ (ih (m - Finsupp.single i.swap 1)
      (show (m - Finsupp.single i.swap 1).degree < k.degree by omega) ?_)
    simp only [Finsupp.tsub_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hne,
      tsub_zero]
    omega

theorem off_diagonal (m n : ι → ℕ) (hm : m ≠ n) : moment S (joined m n) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
  rcases lt_or_gt_of_ne hi with hi|hi
  · exact unbalanced hs he _ (.inr i) hi
  · exact unbalanced hs he _ (.inl i) hi

theorem diagonal_weight (m : ι →₀ ℕ) : moment S (joined m m) = weight m := by
  induction m using WellFounded.induction (measure Finsupp.degree).wf with
  | h m ih =>
    by_cases he₀ : m = 0
    · subst m
      change moment S (joined 0 0) = weight 0
      simp [zeros,start,weight]
    obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! ho
      exact he₀ (Finsupp.ext ho)
    let t := m - Finsupp.single i 1
    have hm : t + Finsupp.single i 1 = m := reduce m i hi
    have hd : t.degree + 1 = m.degree := drop_degree m i hi
    have ha := ih t (show t.degree < m.degree by omega)
    have hm' : joined m m =
        joined t t + Finsupp.single (.inr i) 1 + Finsupp.single (.inl i) 1 := by
      rw [← hm]
      ext (j|j) <;> by_cases hj : j = i <;>
        simp [left,right,hj,Ne.symm]
    rw [hm',step hs he,Sum.swap_inl,add_tsub_cancel_right,ha,
      Finsupp.add_apply,right,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one,← weight_succ,hm]

theorem diagonal (m : ι → ℕ) : moment S (joined m m) = ((∏ i, (m i).factorial : ℕ) : ℂ) := by
  simpa [weight] using diagonal_weight hs he (Finsupp.equivFunOnFinite.symm m)

end Upq.Oscillator.Gaussian
end
