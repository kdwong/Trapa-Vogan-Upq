import Upq.Shapes

/-! # The length and containment inequalities for stable labels -/

noncomputable section
open ClassicalFPP
namespace Upq.Shape
variable {p q r s : ℕ}

theorem attached_bounds {x : Fin p → ℝ} {y : Fin q → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, y j ≤ 0) (i : Fin r) :
    (0 < attachEnds r x y i → i.val < p) ∧ (attachEnds r x y i < 0 → r-q ≤ i.val) := by
  unfold attachEnds
  split_ifs with h k
  · exact ⟨fun _ ↦ h, fun e ↦ False.elim ((hx _).not_gt e)⟩
  · exact ⟨fun e ↦ False.elim ((hy _).not_gt e), fun _ ↦ k⟩
  · simp

theorem fits (Q : Shape p q) : Fits p q (Q.target r s).val := by
  have hu (i : Fin r) := attached_bounds (x := Q.pos.val.top) (y := Q.neg.val.bottom)
    (fun k ↦ Q.hp (.inl k)) (fun k ↦ Q.hn (.inr k)) i
  have hd (j : Fin s) := attached_bounds (x := Q.pos.val.bottom) (y := Q.neg.val.top)
    (fun k ↦ Q.hp (.inr k)) (fun k ↦ Q.hn (.inl k)) j
  refine ⟨fun i ↦ (hu i).1, fun i ↦ (hu i).2, ?_, ?_⟩
  · intro j hj
    apply (hd j).1
    simp only [target] at hj
    linarith
  · intro j hj
    apply (hd j).2
    simp only [target] at hj
    linarith

def Inside (R Q : Shape p q) : Prop :=
  (∀ i, entry R.pos.val i ≤ entry Q.pos.val i) ∧ (∀ i, entry Q.neg.val i ≤ entry R.neg.val i)

theorem attached_compare {x X : Fin p → ℝ} {y Y : Fin q → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, y j ≤ 0) (hu : ∀ i, x i ≤ X i) (hv : ∀ j, Y j ≤ y j)
    (i : Fin r) : max (attachEnds r x y i) 0 ≤ max (attachEnds r X Y i) 0 ∧
      min (attachEnds r X Y i) 0 ≤ min (attachEnds r x y i) 0 := by
  unfold attachEnds
  split_ifs
  · exact ⟨max_le_max (hu _) le_rfl, by rw [min_eq_right (hx _)]; exact min_le_right _ _⟩
  · exact ⟨by rw [max_eq_right (hy _)]; exact le_max_right _ _, min_le_min (hv _) le_rfl⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem Inside.contained {R Q : Shape p q} (h : R.Inside Q) :
    Contained 0 (q-p) (R.target r s).val (Q.target r s).val := by
  rintro (i|j)
  · simp only [entry_top, vacuum, target, Int.cast_zero, sub_zero]
    exact attached_compare (fun i ↦ R.hp (.inl i)) (fun j ↦ R.hn (.inr j))
      (fun i ↦ h.1 (.inl i)) (fun j ↦ h.2 (.inr j)) i
  · simp only [entry_bottom, vacuum, target, Int.cast_sub, Int.cast_natCast,
      sub_sub_eq_add_sub, sub_add_cancel, add_sub_cancel_right]
    exact attached_compare (fun i ↦ R.hp (.inr i)) (fun j ↦ R.hn (.inl j))
      (fun i ↦ h.1 (.inr i)) (fun j ↦ h.2 (.inl j)) j

end Upq.Shape
