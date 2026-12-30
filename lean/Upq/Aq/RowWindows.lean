import Upq.Aq.RowCuts

/-! # Dominance and separation for the three lower compact factors -/

namespace Upq.Aq.Row
variable {l y r : Row} {b : ℤ}

def triple (l y r : Row) := l ++ y ++ r
def Upper (l : Row) (b : ℤ) := l.Decreasing ∧ ∀ z ∈ l, b ≤ z
def Lower (r : Row) (b : ℤ) := r.Decreasing ∧ ∀ z ∈ r, z ≤ -b

theorem levi (hl : Upper l b) (hy : Decreasing y) (hr : Lower r b) :
    LeviDominant (triple l y r) l.length (l.length + y.length) b := by
  unfold triple
  constructor
  · intro i hi
    simp only [List.length_append] at hi
    constructor
    · intro h
      rw [List.getElem_append_left (by simp; omega),List.getElem_append_left h]
      exact hl.2 _ (List.getElem_mem _)
    · intro h
      rw [List.getElem_append_right (by simp; omega)]
      exact hr.2 _ (List.getElem_mem _)
  · intro i j hi hj hij h
    simp only [List.length_append] at hi hj
    rcases h with h|⟨h,h'⟩|h
    · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left h,
        List.getElem_append_left (by simp; omega),List.getElem_append_left (by omega)]
      exact List.pairwise_iff_getElem.mp hl.1 _ _ _ _ hij
    · rw [List.getElem_append_left (by simpa using h'), List.getElem_append_right (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right h]
      exact List.pairwise_iff_getElem.mp hy _ _ _ _ (by omega)
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      exact List.pairwise_iff_getElem.mp hr.1 _ _ _ _ (by simp; omega)

theorem window (hb : 0 ≤ b) (hl : Upper l b) (h : Bound y b) (hr : Lower r b) :
    Window (triple l y r) l.length (l.length + y.length) b := by
  unfold Window triple
  intro i hi
  simp only [List.length_append] at hi
  rcases lt_or_ge i l.length with he|he
  · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left he]
    have := hl.2 _ (List.getElem_mem he)
    omega
  rcases lt_or_ge i (l.length + y.length) with h'|h'
  · rw [List.getElem_append_left (by simpa using h'),List.getElem_append_right he]
    have := h _ (List.getElem_mem (show i - l.length < y.length by omega))
    omega
  · rw [List.getElem_append_right (by simpa using h')]
    simp only [List.length_append]
    have := hr.2 _ (List.getElem_mem (show i - (l.length + y.length) < r.length by omega))
    omega

theorem sorted_triple (hb : 0 ≤ b) (hl : Upper l b) (hd : Decreasing y)
    (h : Bound y b) (hr : Lower r b) : Decreasing (triple l y r) := by
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hl.1,hd,?_⟩,hr.1,?_⟩
  · exact fun a ha z hz ↦ (h z hz).2.trans (hl.2 a ha)
  · intro a ha z hz
    have := hr.2 z hz
    rcases List.mem_append.mp ha with ha|ha
    · exact this.trans ((neg_le_self hb).trans (hl.2 a ha))
    · exact this.trans (h a ha).1

def bump (b : ℤ) (w : Row) : Row := w.map (fun x ↦ x+b)

theorem upper_bump {x : Row} (hx : x.Decreasing) (h : ∀ z ∈ x, 0 ≤ z) (b : ℤ) :
    Upper (bump b x) b := by
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun {_ _} ht ↦ add_le_add_left ht _) hx),?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have := h i hi
  omega

theorem lower_bump {x : Row} (hx : x.Decreasing) (h : ∀ z ∈ x, z ≤ 0) (b : ℤ) :
    Lower (bump (-b) x) b := by
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun {_ _} ht ↦ add_le_add_left ht _) hx),?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have := h i hi
  omega

end Upq.Aq.Row
