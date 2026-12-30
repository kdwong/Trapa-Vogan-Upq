import ClassicalFPP.SectionSixProjection

/-! The strict compact boundaries and mixed-parity interface in Section 6. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionSix

theorem site_mem_sites {p q ε δ : ℕ} (α : Weight p) (β : Weight q) (i : Fin p) :
    site α ε i ∈ sites α β ε δ := Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩))

/-- The raw difference includes one half of each endpoint multiplicity. -/
theorem rawContent_row_gap (S : Multiset ℕ) (κ : ℝ) {B C : ℕ}
    (hB : B ∈ S) (hC : C ∈ S) (hCB : C < B) :
    rawContent S κ B - rawContent S κ C ≤
      (B : ℝ) - C - ((S.count B : ℝ) + S.count C) / 2 := by
  have hcount : (S.filter (· < C)).card + S.count C ≤ (S.filter (· < B)).card := by
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add]
    apply Multiset.card_le_card
    have hn : S.filter (fun x ↦ x < C ∧ C = x) = 0 :=
      Multiset.filter_eq_nil.mpr fun _ _ hx ↦ hx.1.ne hx.2.symm
    rw [Multiset.filter_add_filter, hn, add_zero]
    exact Multiset.monotone_filter_right S fun x hx ↦
      hx.elim (fun h ↦ h.trans hCB) (· ▸ hCB)
  have hcount' : ((S.filter (· < C)).card : ℝ) + S.count C ≤
      ((S.filter (· < B)).card : ℝ) := by exact_mod_cast hcount
  have hB' : 1 ≤ S.count B := Multiset.count_pos.mpr hB
  have hC' : 1 ≤ S.count C := Multiset.count_pos.mpr hC
  dsimp [rawContent]
  rw [Nat.cast_sub hB', Nat.cast_sub hC']
  push_cast
  linarith

theorem content_row_gap (S : Multiset ℕ) (κ : ℝ) {B C : ℕ}
    (hB : B ∈ S) (hC : C ∈ S) (hCB : C < B) :
    content S κ B - content S κ C ≤ (B : ℝ) - C - 1 := by
  have h := rawContent_row_gap S κ hB hC hCB
  have hB' : (1 : ℝ) ≤ S.count B := by exact_mod_cast Multiset.count_pos.mpr hB
  have hC' : (1 : ℝ) ≤ S.count C := by exact_mod_cast Multiset.count_pos.mpr hC
  have hd : (C : ℝ) + 1 ≤ B := by exact_mod_cast hCB
  apply sub_le_iff_le_add.mpr
  apply max_le
  · linarith [content_nonneg S κ C]
  · have := le_max_right 0 (rawContent S κ C)
    change rawContent S κ C ≤ content S κ C at this
    linarith

/-- Equal consecutive compact entries have content difference at most one. -/
theorem equal_entries_content_gap {p q ε δ : ℕ} (α : Weight (p + 1)) (β : Weight q)
    (κ : ℝ) (i : Fin p) (he : α i.castSucc = α i.succ) :
    content (sites α β ε δ) κ (site α ε i.castSucc) -
      content (sites α β ε δ) κ (site α ε i.succ) ≤ 1 := by
  have hs : site α ε i.castSucc = site α ε i.succ + 2 := by
    have := i.isLt
    dsimp [site]
    omega
  have h := content_row_gap (sites α β ε δ) κ
    (site_mem_sites α β i.castSucc) (site_mem_sites α β i.succ) (by omega)
  have hs' : (site α ε i.castSucc : ℝ) = site α ε i.succ + 2 := by exact_mod_cast hs
  linarith

theorem strict_compact_boundary {p q ε δ : ℕ} {α : Weight (p + 1)}
    (hα : Antitone α) (β : Weight q) (κ : ℝ) (i : Fin p)
    (hc : 1 < content (sites α β ε δ) κ (site α ε i.castSucc) -
      content (sites α β ε δ) κ (site α ε i.succ)) : α i.succ < α i.castSucc := by
  have hle := hα (Fin.castSucc_le_succ i)
  by_contra hn
  have he : α i.castSucc = α i.succ := by omega
  linarith [equal_entries_content_gap (ε := ε) (δ := δ) α β κ i he]

theorem mixed_singleton_nonpositive (S : Multiset ℕ) {B : ℕ}
    (hB : S.count B = 1) (hc : rawContent S (1 / 2) B ≤ 0) :
    rawContent S (1 / 2) B ≤ -1 / 2 := by
  have he : rawContent S (1 / 2) B = (B : ℝ) - 1 / 2 - (S.filter (· < B)).card := by
    simp [rawContent, hB]
  rw [he] at hc ⊢
  have hlt : (B : ℝ) < (S.filter (· < B)).card + 1 := by linarith
  have hn : B < (S.filter (· < B)).card + 1 := by exact_mod_cast hlt
  have hn' : (B : ℝ) ≤ (S.filter (· < B)).card := by exact_mod_cast (show B ≤ _ by omega)
  linarith

/-- Across equal compact entries in mixed parity, a zero lower content
forces the upper raw content to be at most one half, including tied endpoints. -/
theorem mixed_zero_interface (S : Multiset ℕ) {B C : ℕ}
    (hB : B ∈ S) (hC : C ∈ S) (hstep : B = C + 2)
    (hc : rawContent S (1 / 2) C ≤ 0) : rawContent S (1 / 2) B ≤ 1 / 2 := by
  have h := rawContent_row_gap S (1 / 2) hB hC (by omega)
  have hs : (B : ℝ) = C + 2 := by exact_mod_cast hstep
  have hmB : 1 ≤ S.count B := Multiset.count_pos.mpr hB
  have hmC : 1 ≤ S.count C := Multiset.count_pos.mpr hC
  by_cases hsingle : S.count C = 1 ∧ S.count B = 1
  · have hl := mixed_singleton_nonpositive S hsingle.1 hc
    rw [hsingle.1, hsingle.2] at h
    norm_num only [Nat.cast_one] at h
    linarith
  · have hm : 3 ≤ S.count B + S.count C := by omega
    have hm' : (3 : ℝ) ≤ (S.count B : ℝ) + S.count C := by exact_mod_cast hm
    linarith

end ClassicalFPP.SectionSix
