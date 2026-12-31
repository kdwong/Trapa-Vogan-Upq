import Upq.BlockOperators

/-! # Independent matrix units on the fixed summand -/

noncomputable section
namespace Upq.Kernel
open Matrix
open scoped Matrix
variable {p n : ℕ}

def upperUnits (p n : ℕ) : Set (Mat p n) :=
  {E | ∃ a b : Fin p, E = single (.inl a) (.inl b) 1}

def lowerUnits (p n : ℕ) : Set (Mat p n) :=
  {E | E = 1 ∨ E = 0 ∨ ∃ i j : Fin n, E = single (.inr i) (.inr j) 1}

theorem upper_adj (E : Mat p n) (h : E ∈ upperUnits p n) : Eᴴ ∈ upperUnits p n := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨b,a,by simp⟩

theorem lower_closed : Invariant.Closed (lowerUnits p n) where
  one := Or.inl rfl
  mul := by
    rintro A ha B hb
    rcases ha with rfl | rfl | ⟨i,j,rfl⟩
    · rwa [one_mul]
    · rw [zero_mul]; exact Or.inr (Or.inl rfl)
    rcases hb with rfl | rfl | ⟨k,l,rfl⟩
    · rw [mul_one]; exact Or.inr (Or.inr ⟨_,_,rfl⟩)
    · rw [mul_zero]; exact Or.inr (Or.inl rfl)
    by_cases he : j = k
    · subst k
      rw [single_mul_single_same,one_mul]
      exact Or.inr (Or.inr ⟨_,_,rfl⟩)
    rw [single_mul_single_of_ne (1 : ℂ) (.inr i : Index p n) (.inr j : Index p n)
      (.inr k : Index p n) (fun e ↦ he (Sum.inr.inj e))]
    exact Or.inr (Or.inl rfl)
  adj := by
    rintro A (rfl|rfl|⟨i,j,rfl⟩)
    · rw [conjTranspose_one]; exact Or.inl rfl
    · rw [conjTranspose_zero]; exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr ⟨j,i,by simp⟩)

theorem lower_central :
    Invariant.central (lowerUnits p n) ≤ Submodule.span ℂ (insert 1 (upperUnits p n)) := by
  intro A ha
  have eq (i j : Fin n) (x y : Index p n) :
      ((single (.inr i) (.inr j) 1 : Mat p n) * A) x y = (A * (single (.inr i) (.inr j) 1 : Mat p n)) x y :=
    congrArg (fun M : Mat p n ↦ M x y) (ha _ (Or.inr (Or.inr ⟨i,j,rfl⟩)))
  have hs : ∃ c : ℂ, ∀ i j : Fin n, A (.inr i) (.inr j) = if i = j then c else 0 := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => exact ⟨0,fun i ↦ isEmptyElim i⟩
    | inr h =>
      obtain ⟨a⟩ := h
      refine ⟨A (.inr a) (.inr a),fun i j ↦ ?_⟩
      have he := eq j a (.inr i) (.inr a)
      by_cases hi : i = j
      · subst j
        simpa using he.symm
      simpa [hi,single_mul_apply_of_ne _ _ _ _ _ (show Sum.inr (α := Fin p) i ≠ .inr j
        from fun e ↦ hi (Sum.inr.inj e))] using he.symm
  obtain ⟨c,hc⟩ := hs
  rw [← sub_add_cancel A (c • 1)]
  refine Submodule.add_mem _ (Invariant.span_units _ _ ?_) (Submodule.smul_mem _ c
    (Submodule.subset_span (Set.mem_insert _ _)))
  rintro (a|i) (b|j) hn
  · exact ⟨a,b,rfl⟩
  · have he := eq j j (.inl a) (.inr j)
    simp [Matrix.mul_apply,Matrix.single_apply] at he
    exact (hn (by simp [← he])).elim
  · have he := eq i i (.inr i) (.inl b)
    simp [Matrix.mul_apply,Matrix.single_apply] at he
    exact (hn (by simp [he])).elim
  · exact (hn (by simp [hc,Matrix.one_apply,mul_ite])).elim

end Upq.Kernel
