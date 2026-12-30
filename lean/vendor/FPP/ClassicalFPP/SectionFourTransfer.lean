import ClassicalFPP.SectionFourContents

/-! The content and horizontal-strip inequalities in Lemma 4.2. -/

noncomputable section

namespace ClassicalFPP.SectionFour

theorem content_zero (sites : Multiset ℕ) : splitSymplecticContent sites 0 = 0 := by
  apply max_eq_left
  have h₁ := Nat.cast_nonneg (α := ℝ) (sites.filter (· < 0)).card
  have h₂ := Nat.cast_nonneg (α := ℝ) (sites.count 0 - 1)
  push_cast
  linarith

theorem signedContent_of_nonneg {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : 0 ≤ site μ i) :
    signedContent μ i = splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := by
  rcases hi.eq_or_lt with h | h
  · simp [signedContent, ← h, content_zero]
  · simp [signedContent, Int.sign_eq_one_of_pos h]

theorem signedContent_of_nonpos {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : site μ i ≤ 0) :
    signedContent μ i = -splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := by
  rcases hi.eq_or_lt with h | h
  · simp [signedContent, h, content_zero]
  · simp [signedContent, Int.sign_eq_neg_one_of_neg h]

theorem site_mem_absoluteSites {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) :
    (site μ i).natAbs ∈ absoluteSites μ :=
  Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩

theorem site_spacing {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {i j : Fin n} (hij : i < j) : site μ j + 2 ≤ site μ i := by
  have hm := hμ hij.le
  have hv : i.val < j.val := hij
  dsimp only [site]
  omega

theorem abs_signedContent {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) :
    |signedContent μ i| = splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := by
  rcases le_total 0 (site μ i) with h | h
  · rw [signedContent_of_nonneg μ i h, abs_of_nonneg (le_max_left _ _)]
  · rw [signedContent_of_nonpos μ i h, abs_neg, abs_of_nonneg (le_max_left _ _)]

theorem absoluteContent_monotone {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hij : (site μ i).natAbs ≤ (site μ j).natAbs) :
    splitSymplecticContent (absoluteSites μ) (site μ i).natAbs ≤
      splitSymplecticContent (absoluteSites μ) (site μ j).natAbs := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h := splitSymplecticContent_monotone_on_sites μ hμ
    have hs (k : Fin (n + 1)) : site μ k = μ k + (n : ℤ) - 2 * k.val := by
      simp only [site, Nat.cast_add, Nat.cast_one]; ring
    have h' : MonotoneOn (splitSymplecticContent (absoluteSites μ))
        {b | b ∈ absoluteSites μ} := by
      simpa only [absoluteSites, hs] using h
    exact h' (site_mem_absoluteSites μ i) (site_mem_absoluteSites μ j) hij

/-- The signed contents of a dominant compact weight are dominant. -/
theorem signedContent_antitone {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    Antitone (signedContent μ) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have hy : site μ j ≤ site μ i := by have := site_spacing μ hμ hij; omega
  by_cases hj : 0 ≤ site μ j
  · have hi := hj.trans hy
    rw [signedContent_of_nonneg μ _ hi, signedContent_of_nonneg μ _ hj]
    apply absoluteContent_monotone μ hμ
    have h₁ := Int.natCast_natAbs (site μ i)
    have h₂ := Int.natCast_natAbs (site μ j)
    rw [abs_of_nonneg hi] at h₁
    rw [abs_of_nonneg hj] at h₂
    omega
  by_cases hi : site μ i ≤ 0
  · have hj' : site μ j ≤ 0 := le_of_not_ge hj
    rw [signedContent_of_nonpos μ _ hi, signedContent_of_nonpos μ _ hj']
    apply neg_le_neg
    apply absoluteContent_monotone μ hμ
    have h₁ := Int.natCast_natAbs (site μ i)
    have h₂ := Int.natCast_natAbs (site μ j)
    rw [abs_of_nonpos hi] at h₁
    rw [abs_of_nonpos hj'] at h₂
    omega
  · rw [signedContent_of_nonneg μ _ (le_of_not_ge hi),
      signedContent_of_nonpos μ _ (le_of_not_ge hj)]
    exact (neg_nonpos.mpr (le_max_left _ _)).trans (le_max_left _ _)

/-- The adjacent-coordinate inequality in Lemma 4.2, for every dominant
integral compact weight. -/
theorem adjacent_content_bound {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i : Fin n) :
    signedContent μ i.castSucc - signedContent μ i.succ ≤
      (μ i.castSucc : ℝ) - μ i.succ + 1 := by
  let a := site μ i.castSucc
  let b := site μ i.succ
  have hab : b + 2 ≤ a := site_spacing μ hμ Fin.castSucc_lt_succ
  have hs : (a : ℝ) - b - 1 = (μ i.castSucc : ℝ) - μ i.succ + 1 := by
    simp only [a, b, site, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Int.cast_mul, Int.cast_ofNat, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one]
    ring
  have ha : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hb : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  by_cases hbp : 0 < b
  · have hap : 0 < a := by omega
    rw [signedContent_of_nonneg μ _ (by change 0 ≤ a; omega),
      signedContent_of_nonneg μ _ (by change 0 ≤ b; omega)]
    have hl : b.natAbs < a.natAbs := by
      have h₁ := Int.natCast_natAbs a
      have h₂ := Int.natCast_natAbs b
      rw [abs_of_pos hap] at h₁
      rw [abs_of_pos hbp] at h₂
      omega
    have h := splitSymplecticContent_row_gap (absoluteSites μ)
      (site_mem_absoluteSites μ i.succ) hl
    change splitSymplecticContent _ a.natAbs - splitSymplecticContent _ b.natAbs ≤ _
    rw [ha, hb, abs_of_pos (by exact_mod_cast hap), abs_of_pos (by exact_mod_cast hbp), hs] at h
    exact h
  by_cases han : a ≤ 0
  · have hbn : b ≤ 0 := by omega
    rw [signedContent_of_nonpos μ _ han, signedContent_of_nonpos μ _ hbn]
    have hl : a.natAbs < b.natAbs := by
      have h₁ := Int.natCast_natAbs a
      have h₂ := Int.natCast_natAbs b
      rw [abs_of_nonpos han] at h₁
      rw [abs_of_nonpos hbn] at h₂
      omega
    have h := splitSymplecticContent_row_gap (absoluteSites μ)
      (site_mem_absoluteSites μ i.castSucc) hl
    rw [hb, ha, abs_of_nonpos (by exact_mod_cast hbn), abs_of_nonpos (by exact_mod_cast han)] at h
    change -splitSymplecticContent _ a.natAbs - -splitSymplecticContent _ b.natAbs ≤ _
    linarith [hs]
  · have hap : 0 < a := lt_of_not_ge han
    have hbn : b ≤ 0 := le_of_not_gt hbp
    rw [signedContent_of_nonneg μ _ hap.le, signedContent_of_nonpos μ _ hbn]
    have hm : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (ne_of_gt hap)
    have h := splitSymplecticContent_junction (absoluteSites μ) (e := b.natAbs) hm
    rw [ha, hb, abs_of_pos (by exact_mod_cast hap), abs_of_nonpos (by exact_mod_cast hbn)] at h
    change splitSymplecticContent _ a.natAbs - -splitSymplecticContent _ b.natAbs ≤ _
    linarith [hs]

/-- If both contents at the junction are nonzero, the compact highest
weight has a gap of at least two there. -/
theorem junction_nonzero_contents_gap {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i : Fin n) (hp : 0 < signedContent μ i.castSucc) (hn : signedContent μ i.succ < 0) :
    2 ≤ μ i.castSucc - μ i.succ := by
  have hpa : 0 < site μ i.castSucc := by
    by_contra h
    rw [signedContent_of_nonpos μ _ (le_of_not_gt h)] at hp
    have hg : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i.castSucc).natAbs := le_max_left _ _
    linarith
  have hna : site μ i.succ < 0 := by
    by_contra h
    rw [signedContent_of_nonneg μ _ (le_of_not_gt h)] at hn
    have hg : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i.succ).natAbs := le_max_left _ _
    linarith
  rw [signedContent_of_nonneg μ _ hpa.le] at hp
  rw [signedContent_of_nonpos μ _ hna.le] at hn
  have ha := Int.natCast_natAbs (site μ i.castSucc)
  have hb := Int.natCast_natAbs (site μ i.succ)
  rw [abs_of_pos hpa] at ha
  rw [abs_of_neg hna] at hb
  have he : ((site μ i.castSucc).natAbs : ℤ) + (site μ i.succ).natAbs =
      μ i.castSucc - μ i.succ + 2 := by
    rw [ha, hb]
    simp only [site, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hpos : 1 ≤ (site μ i.castSucc).natAbs := Int.natAbs_pos.mpr (ne_of_gt hpa)
  obtain ⟨hz, ho⟩ := splitSymplecticContent_junction_small (absoluteSites μ) hpos
    (site_mem_absoluteSites μ i.succ)
  have hm := hμ (Fin.castSucc_le_succ i)
  by_contra h
  have hcases : μ i.castSucc - μ i.succ = 0 ∨ μ i.castSucc - μ i.succ = 1 := by omega
  rcases hcases with hzero | hone
  · have hsum : (site μ i.castSucc).natAbs + (site μ i.succ).natAbs = 2 := by omega
    rw [(hz hsum).1] at hp
    exact lt_irrefl _ hp
  · have hsum : (site μ i.castSucc).natAbs + (site μ i.succ).natAbs = 3 := by omega
    have hh := ho hsum
    have hg : 0 < splitSymplecticContent (absoluteSites μ) (site μ i.succ).natAbs := by
      linarith only [hn]
    have hne := mul_ne_zero (ne_of_gt hp) (ne_of_gt hg)
    exact hne hh

/-- A horizontal strip of two boxes, expressed in highest-weight coordinates.
The interlacing inequalities ensure that the two boxes occupy distinct
columns. -/
def IsHorizontalTwoStrip {n : ℕ} (μ τ : Fin n → ℤ) : Prop :=
  Antitone μ ∧ Antitone τ ∧ (∀ i, μ i ≤ τ i) ∧
    (∑ i, (τ i - μ i)) = 2 ∧
      ∀ i j, i < j → τ j ≤ μ i

/-- Increasing two distinct coordinates gives a horizontal strip precisely
when dominance and the inequality between the changed rows hold. -/
theorem horizontalTwoStrip_of_two_increases {n : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ) (i j : Fin n) (hij : i < j)
    (hdom : Antitone (fun k ↦ μ k + (if k = i then 1 else 0) + (if k = j then 1 else 0)))
    (hstrip : μ j < μ i) :
    IsHorizontalTwoStrip μ (fun k ↦ μ k + (if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
  classical
  refine ⟨hμ, hdom, ?_, ?_, ?_⟩
  · intro k; dsimp only; split_ifs <;> omega
  · change (∑ k, (μ k + (if k = i then 1 else 0) + (if k = j then 1 else 0) - μ k)) = 2
    have he (k : Fin n) :
        μ k + (if k = i then 1 else 0) + (if k = j then 1 else 0) - μ k =
          (if k = i then 1 else 0) + (if k = j then 1 else 0) := by ring
    simp_rw [he]
    simp [Finset.sum_add_distrib]
  · intro a b hab
    by_cases hb : b = j
    · subst b
      by_cases ha : a = i
      · subst a
        simp only [if_true]
        omega
      have h' := hdom hab.le
      have haj : a ≠ j := ne_of_lt hab
      simp only [ha, haj, if_false, add_zero, hij.ne.symm, if_true] at h' ⊢
      exact h'
    · by_cases hb' : b = i
      · subst b
        have h' := hdom hab.le
        have ha : a ≠ i := hab.ne
        have haj : a ≠ j := ne_of_lt (hab.trans hij)
        simp only [ha, haj, if_false, add_zero, if_true, hij.ne] at h' ⊢
        exact h'
      · simp only [hb, hb', if_false, add_zero]
        exact hμ hab.le

end ClassicalFPP.SectionFour
