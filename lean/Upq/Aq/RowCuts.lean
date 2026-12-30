import Upq.Aq.CompactRows
import Mathlib.Data.Finset.Card

/-! # Isolation of the identity term in a compact row -/

namespace Upq.Aq.Row
variable {x y : Row} {l r : ℕ} {b : ℤ}

/-- A row with first l entries in the upper interval and final
entries starting at r in the lower interval. -/
def Window (x : Row) (l r : ℕ) (b : ℤ) : Prop :=
  ∀ (i : ℕ) (_ : i < x.length),
    (i < l → b ≤ x[i]) ∧ (l ≤ i → x[i] ≤ b) ∧
    (r ≤ i → x[i] ≤ -b) ∧ (i < r → -b ≤ x[i])

def LeviDominant (y : Row) (l r : ℕ) (b : ℤ) : Prop :=
  (∀ (i : ℕ) (_ : i < y.length), (i < l → b ≤ y[i]) ∧ (r ≤ i → y[i] ≤ -b)) ∧
  ∀ (i j : ℕ) (_ : i < y.length) (_ : j < y.length), i < j →
    (j < l ∨ (l ≤ i ∧ j < r) ∨ r ≤ i) → y[j] ≤ y[i]

theorem invariant {ι : Type} [Fintype ι] (σ : Equiv.Perm ι)
    (P : ι → Prop) (h : ∀ i, P i → P (σ i)) (i) : P (σ i) ↔ P i := by
  classical
  let s := Finset.univ.filter P
  have he : s.image σ = s := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective s σ.injective).ge
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i (Finset.mem_filter.mp hi).2⟩
  constructor
  · intro hi
    have hmem : σ i ∈ s.image σ := by
      rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hmem
    exact σ.injective heq ▸ (Finset.mem_filter.mp hj).2
  · exact h i

theorem window_identity {σ : Equiv.Perm (Fin x.length)} (h : Dot x y σ)
    (hx : Decreasing x) (hw : Window x l r b) (hy : LeviDominant y l r b) : σ = 1 := by
  have hleft := invariant σ (fun i ↦ i.val < l) (by
    intro i hi
    by_contra! hi'
    have he := (hy.1 i (i.isLt.trans_eq h.1)).1 hi
    rw [h.2 i] at he
    have := (hw (σ i) (σ i).isLt).2.1 hi'
    omega)
  have hright := invariant σ (fun i ↦ r ≤ i.val) (by
    intro i hi
    by_contra! hi'
    have he := (hy.1 i (i.isLt.trans_eq h.1)).2 hi
    rw [h.2 i] at he
    have := (hw (σ i) (σ i).isLt).2.2.2 hi'
    omega)
  have hs : StrictMono σ := by
    intro i j hij
    by_cases ht : j.val < l ∨ (l ≤ i.val ∧ j.val < r) ∨ r ≤ i.val
    · apply h.ordered hx hij (i.isLt.trans_eq h.1) (j.isLt.trans_eq h.1)
      exact hy.2 i j _ _ hij ht
    · have hli := hleft i
      have hlj := hleft j
      have hri := hright i
      have hrj := hright j
      omega
  exact Equiv.ext fun i ↦ congrFun hs.eq_id i

end Upq.Aq.Row
