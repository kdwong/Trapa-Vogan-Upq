import Upq.Minimum

/-! # Stable labels for the four Schur functors in (9)

In a pair of dominant weights, the positive rows are U,W and the
nonpositive rows are the reversed negatives of Z,V, respectively. -/

noncomputable section
open ClassicalFPP
namespace Upq
variable {p q r s : ℕ}

structure Shape (p q : ℕ) where
  pos : Dominant p q
  neg : Dominant p q
  hp : ∀ i, 0 ≤ entry pos.val i
  hn : ∀ i, entry neg.val i ≤ 0

theorem attached_integral {x : Fin p → ℝ} {y : Fin q → ℝ}
    (hx : ∀ i, ∃ m : ℤ, x i = m) (hy : ∀ j, ∃ m : ℤ, y j = m)
    (i : Fin r) : ∃ m : ℤ, attachEnds r x y i = m := by
  rcases attachEnds_cases x y i with ⟨j,h⟩ | ⟨j,h⟩ | h
  · rw [h]; exact hx j
  · rw [h]; exact hy j
  · exact ⟨0,h.trans Int.cast_zero.symm⟩

namespace Shape
variable (Q : Shape p q)

def target (r s : ℕ) : Dominant r s :=
  ⟨⟨attachEnds r Q.pos.val.top Q.neg.val.bottom,
    fun i ↦ attachEnds s Q.pos.val.bottom Q.neg.val.top i - ((p : ℝ) - q)⟩, by
    obtain ⟨hu,hw,iu,iw⟩ := Q.pos.property
    obtain ⟨hz,hv,iz,iv⟩ := Q.neg.property
    refine ⟨attachEnds_antitone hu hv (fun i ↦ Q.hp (.inl i)) (fun j ↦ Q.hn (.inr j)),
      ?_, attached_integral iu iv, ?_⟩
    · intro i j hij
      exact sub_le_sub_right (attachEnds_antitone (r := s) hw hz
        (fun k ↦ Q.hp (.inr k)) (fun k ↦ Q.hn (.inl k)) hij) _
    · intro i
      obtain ⟨n, hn⟩ := attached_integral iw iz i
      refine ⟨n - (p - q : ℤ), ?_⟩
      simp only [hn, Int.cast_sub, Int.cast_natCast]⟩

theorem target_pos (hr : p+q ≤ r) (hs : p+q ≤ s) (i : Index p q) :
    entry (Q.target r s).val (positiveSite hr hs i) -
      entry (vacuum r s 0 (q-p)) (positiveSite hr hs i) = entry Q.pos.val i := by
  cases i with
  | inl i =>
    change attachEnds r _ _ (leftPlace _ i) - ((0 : ℤ) : ℝ) = _
    rw [attachEnds_left hr, Int.cast_zero, sub_zero]; rfl
  | inr j =>
    simp only [target, positiveSite, entry, Sum.elim_inr, vacuum, attachEnds_left (show q+p ≤ s by omega),
      Int.cast_sub, Int.cast_natCast]
    ring

theorem target_neg (hr : p+q ≤ r) (hs : p+q ≤ s) (i : Index p q) :
    entry (Q.target r s).val (negativeSite hr hs i) -
      entry (vacuum r s 0 (q-p)) (negativeSite hr hs i) = entry Q.neg.val i := by
  cases i with
  | inl i =>
    simp only [target, negativeSite, entry, Sum.elim_inl, Sum.elim_inr, vacuum, attachEnds_right (show q+p ≤ s by omega),
      Int.cast_sub, Int.cast_natCast]
    ring
  | inr j =>
    change attachEnds r _ _ (rightPlace _ j) - ((0 : ℤ) : ℝ) = _
    rw [attachEnds_right hr, Int.cast_zero, sub_zero]; rfl

def ofWeight (a b : ℤ) (μ : Dominant p q) : Shape p q :=
  ⟨⟨⟨fun i ↦ max (μ.val.top i - a) 0, fun j ↦ max (μ.val.bottom j - b) 0⟩, by
    obtain ⟨hu,hw,iu,iw⟩ := μ.property
    refine ⟨fun _ _ h ↦ max_le_max (sub_le_sub_right (hu h) _) le_rfl,
      fun _ _ h ↦ max_le_max (sub_le_sub_right (hw h) _) le_rfl, ?_, ?_⟩
    · intro i
      obtain ⟨n,h⟩ := iu i
      exact ⟨max (n-a) 0, by simp [h]⟩
    · intro i
      obtain ⟨n,h⟩ := iw i
      exact ⟨max (n-b) 0, by simp [h]⟩⟩,
   ⟨⟨fun i ↦ min (μ.val.top i - a) 0, fun j ↦ min (μ.val.bottom j - b) 0⟩, by
    obtain ⟨hu,hw,iu,iw⟩ := μ.property
    refine ⟨fun _ _ h ↦ min_le_min (sub_le_sub_right (hu h) _) le_rfl,
      fun _ _ h ↦ min_le_min (sub_le_sub_right (hw h) _) le_rfl, ?_, ?_⟩
    · intro i
      obtain ⟨n,h⟩ := iu i
      exact ⟨min (n-a) 0, by simp [h]⟩
    · intro i
      obtain ⟨n,h⟩ := iw i
      exact ⟨min (n-b) 0, by simp [h]⟩⟩,
    by rintro (i | j) <;> exact le_max_right _ _,
    by rintro (i | j) <;> exact min_le_right _ _⟩

@[simp] theorem ofWeight_target (a b : ℤ) (μ : Dominant p q) :
    (ofWeight a b μ).target r s = liftType r s a b μ := rfl

theorem ofWeight_pos (a b : ℤ) (μ : Dominant p q) (i) :
    entry (ofWeight a b μ).pos.val i = max (entry μ.val i - entry (vacuum p q a b) i) 0 := by
  cases i <;> rfl

theorem ofWeight_neg (a b : ℤ) (μ : Dominant p q) (i) :
    entry (ofWeight a b μ).neg.val i = min (entry μ.val i - entry (vacuum p q a b) i) 0 := by
  cases i <;> rfl

end Shape
end Upq
