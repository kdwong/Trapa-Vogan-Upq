import Upq.Aq.Column

/-! # Separation of the restored infinitesimal character -/

namespace Upq.Aq

variable {I J : Columns} {L R : Multiset ℤ} {t : ℤ}

theorem subset_entries {c : Column} (hc : c ∈ J) : c.entries ⊆ entries J := by
  induction J with
  | nil => simp at hc
  | cons d J ih =>
    intro x hx
    rw [entries_cons, Multiset.mem_add]
    rcases List.mem_cons.mp hc with rfl|h
    · exact .inl hx
    · exact .inr (ih h hx)

theorem Column.one_side {c : Column} (ht : t ∉ c.entries) :
    t < c.low ∨ c.high < t := by
  rw [Column.mem_entries] at ht
  omega

theorem below_of_first {c : Column} (hf : Fair (c :: J))
    (ht : t ∉ entries (c :: J)) (hc : c.high < t) :
    ∀ z ∈ entries (c :: J), z < t := by
  have less : ∀ d ∈ c :: J, d.high < t := by
    intro d hd
    have hne : t ∉ d.entries := fun h ↦ ht (subset_entries hd h)
    rcases List.mem_cons.mp hd with rfl|he
    · exact hc
    have h := (List.pairwise_cons.mp hf).1 d he
    rcases Column.one_side hne with hl|hh
    · unfold Column.center at h
      have := c.le_high
      have := d.le_high
      omega
    · exact hh
  suffices ∀ K : Columns, (∀ d ∈ K, d.high < t) → ∀ z ∈ entries K, z < t from this _ less
  intro K
  induction K with
  | nil => simp
  | cons d K ih =>
    intro h z hz
    rcases Multiset.mem_add.mp hz with hx|hx
    · exact (Column.mem_entries.mp hx).2.trans_lt (h d (by simp))
    · exact ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) z hx

theorem split_at_gap (hf : Fair J) (ht : t ∉ entries J) :
    ∃ A B : Columns, J = A ++ B ∧
      entries A = (entries J).filter (t < ·) ∧ entries B = (entries J).filter (· < t) := by
  induction J with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons c J ih =>
    have h₀ : t ∉ c.entries := fun h ↦ ht (Multiset.mem_add.mpr (.inl h))
    rcases Column.one_side h₀ with h|h
    · have ha (x) (hx : x ∈ c.entries) := h.trans_le (Column.mem_entries.mp hx).1
      have hb (x) (hx : x ∈ c.entries) := (ha x hx).not_gt
      obtain ⟨A,B,he,hA,hB⟩ := ih (List.pairwise_cons.mp hf).2
        (fun h ↦ ht (Multiset.mem_add.mpr (.inr h)))
      refine ⟨c :: A,B,by rw [he,List.cons_append],?_,?_⟩
      · rw [entries_cons,entries_cons,Multiset.filter_add,Multiset.filter_eq_self.mpr ha,hA]
      · rw [entries_cons,Multiset.filter_add,Multiset.filter_eq_nil.mpr hb,zero_add,hB]
    · have hl := below_of_first hf ht h
      refine ⟨[],c :: J,rfl,?_,(Multiset.filter_eq_self.mpr hl).symm⟩
      exact (Multiset.filter_eq_nil.mpr fun x hx ↦ (hl x hx).not_gt).symm

theorem separate (hf : Fair J) (he : entries J = L + R)
    (hu : ∀ x ∈ L, t < x) (hl : ∀ x ∈ R, x < t) :
    ∃ A B : Columns, J = A ++ B ∧ entries A = L ∧ entries B = R := by
  have h : t ∉ entries J := by
    rw [he,Multiset.mem_add]
    exact fun ha ↦ ha.elim (fun hx ↦ (hu _ hx).false) (fun hx ↦ (hl _ hx).false)
  obtain ⟨A,B,hj,hA,hB⟩ := split_at_gap hf h
  rw [he,Multiset.filter_add,Multiset.filter_eq_self.mpr hu,
    Multiset.filter_eq_nil.mpr (fun x hx ↦ (hl x hx).not_gt),add_zero] at hA
  rw [he,Multiset.filter_add,Multiset.filter_eq_self.mpr hl,
    Multiset.filter_eq_nil.mpr (fun x hx ↦ (hu x hx).not_gt),zero_add] at hB
  exact ⟨A,B,hj,hA,hB⟩

theorem Fair.append (h : Fair (I ++ J)) : Fair I ∧ Fair J :=
  ⟨(List.pairwise_append.mp h).1, (List.pairwise_append.mp h).2.1⟩

@[simp] theorem upper_append (I J : Columns) : upper (I ++ J) = upper I + upper J := by
  simp [upper]
@[simp] theorem lower_append (I J : Columns) : lower (I ++ J) = lower I + lower J := by
  simp [lower]
@[simp] theorem upper_shift (a : ℤ) (J : Columns) : upper (shift a J) = upper J := by
  simp [shift,upper,Function.comp_def,Column.shift]
@[simp] theorem lower_shift (a : ℤ) (J : Columns) : lower (shift a J) = lower J := by
  simp [shift,lower,Function.comp_def,Column.shift]
@[simp] theorem rank_shift (a : ℤ) (J : Columns) : rank (shift a J) = rank J := by
  simp [rank_eq]

theorem Fair.shift (h : Fair J) (a : ℤ) : Fair (Aq.shift a J) := by
  rw [Fair,Aq.shift,List.pairwise_map]
  refine List.Pairwise.imp ?_ h
  intro x y hxy
  simp only [Column.center,Column.high,Column.shift,Column.size] at hxy ⊢
  omega

end Upq.Aq
