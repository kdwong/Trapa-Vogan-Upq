import ClassicalFPP.SectionFourUnitaryBlockSites

/-! The exact untruncated content of one valid unitary block. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

private def descendingProgression (m : ℕ) (A : ℝ) : Multiset ℝ :=
  Finset.univ.val.map (fun t : Fin m ↦ A - 2 * t.val)

private theorem card_fin_gt (m k : ℕ) :
    (Finset.univ.filter (fun t : Fin m ↦ k < t.val)).card = m - (k + 1) := by
  by_cases hk : k < m
  · have he : Finset.univ.filter (fun t : Fin m ↦ k < t.val) = Finset.Ioi (⟨k, hk⟩ : Fin m) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      rfl
    rw [he, Fin.card_Ioi]
    dsimp only
    omega
  · have he : Finset.univ.filter (fun t : Fin m ↦ k < t.val) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have ht := t.isLt
      omega
    rw [he, Finset.card_empty]
    omega

private theorem card_fin_ge (m k : ℕ) :
    (Finset.univ.filter (fun t : Fin m ↦ k ≤ t.val)).card = m - k := by
  by_cases hk : k < m
  · have he : Finset.univ.filter (fun t : Fin m ↦ k ≤ t.val) = Finset.Ici (⟨k, hk⟩ : Fin m) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      rfl
    rw [he, Fin.card_Ici]
  · have he : Finset.univ.filter (fun t : Fin m ↦ k ≤ t.val) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have ht := t.isLt
      omega
    rw [he, Finset.card_empty]
    omega

private theorem progression_below_zero (m k : ℕ) (A : ℝ) :
    ((descendingProgression m A).filter (· < A - 2 * k)).card = m - (k + 1) := by
  unfold descendingProgression
  rw [Multiset.filter_map, Multiset.card_map]
  have he (t : Fin m) : A - 2 * (t.val : ℝ) < A - 2 * k ↔ k < t.val := by
    constructor
    · intro h
      have hh : (k : ℝ) < t.val := by linarith
      exact_mod_cast hh
    · intro h
      have hh : (k : ℝ) < t.val := by exact_mod_cast h
      linarith
  simp_rw [Function.comp_def, he]
  exact card_fin_gt m k

private theorem progression_below_one (m k : ℕ) (A : ℝ) :
    ((descendingProgression m (A + 1)).filter (· < A - 2 * k)).card = m - (k + 1) := by
  unfold descendingProgression
  rw [Multiset.filter_map, Multiset.card_map]
  have he (t : Fin m) : A + 1 - 2 * (t.val : ℝ) < A - 2 * k ↔ k < t.val := by
    constructor
    · intro h
      have hh : (k : ℝ) < t.val := by linarith
      exact_mod_cast hh
    · intro h
      have hh : (k : ℝ) + 1 ≤ t.val := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith
  simp_rw [Function.comp_def, he]
  exact card_fin_gt m k

private theorem progression_below_neg_one (m k : ℕ) (A : ℝ) :
    ((descendingProgression m (A - 1)).filter (· < A - 2 * k)).card = m - k := by
  unfold descendingProgression
  rw [Multiset.filter_map, Multiset.card_map]
  have he (t : Fin m) : A - 1 - 2 * (t.val : ℝ) < A - 2 * k ↔ k ≤ t.val := by
    constructor
    · intro h
      have hh : (2 : ℤ) * k - 2 * t.val < 1 := by
        exact_mod_cast (show (2 : ℝ) * k - 2 * t.val < 1 by linarith)
      omega
    · intro h
      have hh : (k : ℝ) ≤ t.val := by exact_mod_cast h
      linarith
  simp_rw [Function.comp_def, he]
  exact card_fin_ge m k

private theorem progression_count (m : ℕ) (A : ℝ) (t : Fin m) :
    (descendingProgression m A).count (A - 2 * t.val) = 1 := by
  have hi : Function.Injective (fun u : Fin m ↦ A - 2 * (u.val : ℝ)) := by
    intro u v h
    apply Fin.ext
    have hh : (u.val : ℝ) = v.val := by linarith
    exact_mod_cast hh
  simpa [descendingProgression] using Multiset.count_map_eq_count'
    (fun u : Fin m ↦ A - 2 * (u.val : ℝ)) Finset.univ.val hi t

private theorem progression_count_odd (m k : ℕ) (A : ℝ) (δ : ℤ)
    (hδ : δ = -1 ∨ δ = 1) :
    (descendingProgression m (A + δ)).count (A - 2 * k) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro hx
  obtain ⟨t, _, ht⟩ := Multiset.mem_map.mp hx
  have hh : (2 : ℤ) * t.val - 2 * k = δ := by
    exact_mod_cast (show (2 : ℝ) * t.val - 2 * k = δ by linarith)
  rcases hδ with rfl | rfl <;> omega

private theorem pairProgressions_content (m n k : ℕ) (A : ℝ) (δ : ℤ)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) (hm : k < m)
    (hn : if δ = -1 then k ≤ n else k < n) :
    unitarySiteContent (descendingProgression m A + descendingProgression n (A + δ))
      (A - 2 * k) = A - m - n + ((δ : ℝ) + 1) / 2 := by
  have hc := progression_count m A ⟨k, hm⟩
  have hbelow : ((descendingProgression n (A + δ)).filter (· < A - 2 * k)).card =
      if δ = -1 then n - k else n - (k + 1) := by
    rcases hδ with rfl | rfl | rfl
    · simpa [sub_eq_add_neg] using progression_below_neg_one n k A
    · simpa using progression_below_zero n k A
    · simpa using progression_below_one n k A
  have hcount : (descendingProgression n (A + δ)).count (A - 2 * k) =
      if δ = 0 then 1 else 0 := by
    rcases hδ with rfl | rfl | rfl
    · simpa using progression_count_odd n k A (-1) (Or.inl rfl)
    · norm_num at hn ⊢
      exact progression_count n A ⟨k, hn⟩
    · simpa using progression_count_odd n k A 1 (Or.inr rfl)
  unfold unitarySiteContent
  rw [Multiset.filter_add, Multiset.card_add, progression_below_zero, hbelow,
    Multiset.count_add, hc, hcount]
  rcases hδ with rfl | rfl | rfl
  all_goals norm_num at hn ⊢
  · rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_sub hn]
    push_cast
    ring
  · rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_sub (Nat.succ_le_of_lt hn)]
    push_cast
    ring
  · rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_sub (Nat.succ_le_of_lt hn)]
    push_cast
    ring

private def rowShape (m n : ℕ) (o : ℝ) : Prop :=
  (m = n ∧ (o = 0 ∨ o = 1 / 2 ∨ o = -(1 / 2))) ∨
    (m + 1 = n ∧ o = 0) ∨ (n + 1 = m ∧ o = 0)

private theorem rowShape_swap {m n : ℕ} {o : ℝ} (h : rowShape m n o) :
    rowShape n m (-o) := by
  rcases h with ⟨he, ho⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩
  · refine Or.inl ⟨he.symm, ?_⟩
    rcases ho with rfl | rfl | rfl <;> norm_num
  · exact Or.inr (Or.inr ⟨he, neg_zero⟩)
  · exact Or.inr (Or.inl ⟨he, neg_zero⟩)

private theorem rowProgressions_content (m n : ℕ) (o B : ℝ)
    (hshape : rowShape m n o) (t : Fin m) :
    unitarySiteContent
      (descendingProgression m (B + m - 1 + o) + descendingProgression n (B + n - 1 - o))
      (B + m - 1 + o - 2 * t.val) = B - ((m : ℝ) + n + 1) / 2 := by
  let A := B + m - 1 + o
  obtain ⟨δ, hδ, he, hn⟩ : ∃ δ : ℤ, (δ = -1 ∨ δ = 0 ∨ δ = 1) ∧
      (n : ℝ) - m - 2 * o = δ ∧ (if δ = -1 then t.val ≤ n else t.val < n) := by
    rcases hshape with ⟨hm, ho⟩ | ⟨hm, rfl⟩ | ⟨hm, rfl⟩
    · subst n
      rcases ho with rfl | rfl | rfl
      · exact ⟨0, Or.inr (Or.inl rfl), by norm_num, by simpa using t.isLt⟩
      · exact ⟨-1, Or.inl rfl, by norm_num, by simpa using t.isLt.le⟩
      · exact ⟨1, Or.inr (Or.inr rfl), by norm_num, by simpa using t.isLt⟩
    · refine ⟨1, Or.inr (Or.inr rfl), ?_, ?_⟩
      · have hh : (m : ℝ) + 1 = n := by exact_mod_cast hm
        norm_num
        linarith
      · simpa using (show t.val < n by have := t.isLt; omega)
    · refine ⟨-1, Or.inl rfl, ?_, ?_⟩
      · have hh : (n : ℝ) + 1 = m := by exact_mod_cast hm
        norm_num
        linarith
      · simpa using (show t.val ≤ n by have := t.isLt; omega)
  have hB : B + n - 1 - o = A + δ := by dsimp [A]; linarith
  rw [hB]
  change unitarySiteContent (descendingProgression m A + descendingProgression n (A + δ))
    (A - 2 * t.val) = _
  rw [pairProgressions_content m n t.val A δ hδ t.isLt hn]
  dsimp [A]
  linarith

/-- Every site in one valid unitary block has the same untruncated content. -/
theorem unitaryBlockSites_siteContent (b : UnitaryBlock) (hb : b.IsValid)
    (B x : ℝ) (hx : x ∈ unitaryBlockSites b B) :
    unitarySiteContent (unitaryBlockSites b B) x =
      B - ((b.topSize : ℝ) + b.bottomSize + 1) / 2 := by
  have hs : rowShape b.topSize b.bottomSize b.orientationOffset := by
    have hshape := hb.2.1
    cases hh : b.shape <;>
      simp only [hh] at hshape <;>
      simp only [UnitaryBlock.orientationOffset, hh]
    · exact Or.inl ⟨hshape, Or.inl rfl⟩
    · exact Or.inl ⟨hshape, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨hshape, Or.inr (Or.inr rfl)⟩
    · rcases hshape with h | h
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
  rcases Multiset.mem_add.mp hx with hx | hx
  · obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hx
    exact rowProgressions_content b.topSize b.bottomSize b.orientationOffset B hs t
  · obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hx
    have h := rowProgressions_content b.bottomSize b.topSize (-b.orientationOffset) B
      (rowShape_swap hs) t
    change unitarySiteContent
      (descendingProgression b.topSize (B + b.topSize - 1 + b.orientationOffset) +
        descendingProgression b.bottomSize (B + b.bottomSize - 1 - b.orientationOffset))
      (B + b.bottomSize - 1 - b.orientationOffset - 2 * t.val) = _
    dsimp only [descendingProgression] at h ⊢
    simpa only [sub_eq_add_neg, neg_neg, add_comm, add_left_comm, add_assoc] using h

end ClassicalFPP.SectionFour
