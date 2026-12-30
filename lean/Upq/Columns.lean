import Upq.FirstShapes

/-! # Inserting one vacuum column in each row -/

noncomputable section
open ClassicalFPP
namespace Upq
variable {p q r s : ℕ}

structure Columns (r s : ℕ) where
  top : Fin (r+1)
  bottom : Fin (s+1)

namespace Columns
variable (c : Columns r s)

def old : Index r s → Index (r+1) (s+1) :=
  Sum.map c.top.succAbove c.bottom.succAbove

theorem injective : Function.Injective c.old :=
  Sum.map_injective.mpr ⟨(Fin.strictMono_succAbove c.top).injective,
    (Fin.strictMono_succAbove c.bottom).injective⟩

theorem precedes (i j : Index r s) :
    Precedes (c.old i) (c.old j) ↔ Precedes i j := by
  cases i <;> cases j <;>
    simp [old, Precedes, Fin.succAbove_le_succAbove_iff]

theorem exhaustive (i : Index (r+1) (s+1)) :
    (∃ j, c.old j = i) ∨ i = .inl c.top ∨ i = .inr c.bottom := by
  cases i with
  | inl i =>
    by_cases h : i = c.top
    · exact .inr (.inl (congrArg Sum.inl h))
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    exact .inl ⟨.inl j,rfl⟩
  | inr i =>
    by_cases h : i = c.bottom
    · exact .inr (.inr (congrArg Sum.inr h))
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    exact .inl ⟨.inr j,rfl⟩

def standard (hr : p+q ≤ r) (hs : p+q ≤ s) : Columns r s :=
  ⟨⟨p,by omega⟩,⟨q,by omega⟩⟩

theorem inserted_zero (hr : p+q ≤ r) (x : Fin p → ℝ) (y : Fin q → ℝ) :
    attachEnds (r+1) x y ⟨p,by omega⟩ = 0 :=
  attachEnds_middle x y (by simp) (by simp; omega)

theorem preserve_ends (hr : p+q ≤ r) (x : Fin p → ℝ) (y : Fin q → ℝ) (i : Fin r) :
    attachEnds (r+1) x y (Fin.succAbove ⟨p,by omega⟩ i) = attachEnds r x y i := by
  by_cases h : i.val < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp [attachEnds, h]
  rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
  have hval : i.succ.val = i.val + 1 := rfl
  by_cases he : r-q ≤ i.val
  · have hi : ¬ i.succ.val < p := by omega
    have hj : r+1-q ≤ i.succ.val := by omega
    unfold attachEnds
    rw [dif_neg hi, dif_pos hj, dif_neg h, dif_pos he]
    congr 1
    ext
    simp only
    omega
  · rw [attachEnds_middle x y (by omega) (by omega), attachEnds_middle x y (by omega) (by omega)]

theorem old_entries (hr : p+q ≤ r) (hs : p+q ≤ s) (Q : Shape p q) (i) :
    entry (Q.target (r+1) (s+1)).val ((standard hr hs).old i) = entry (Q.target r s).val i := by
  cases i with
  | inl i => exact preserve_ends hr _ _ i
  | inr j =>
    exact congrArg (fun t : ℝ ↦ t - ((p : ℝ)-q))
      (preserve_ends (show q+p ≤ s by omega) _ _ j)

theorem new_top (hr : p+q ≤ r) (hs : p+q ≤ s) (Q : Shape p q) :
    entry (Q.target (r+1) (s+1)).val (.inl (standard hr hs).top) = 0 :=
  inserted_zero hr _ _

theorem new_bottom (hr : p+q ≤ r) (hs : p+q ≤ s) (Q : Shape p q) :
    entry (Q.target (r+1) (s+1)).val (.inr (standard hr hs).bottom) = (q : ℝ)-p := by
  change attachEnds (s+1) _ _ ⟨q,_⟩ - _ = _
  rw [inserted_zero (show q+p ≤ s by omega)]
  ring

end Columns
end Upq
