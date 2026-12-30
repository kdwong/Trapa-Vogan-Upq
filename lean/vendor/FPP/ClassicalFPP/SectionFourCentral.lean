import ClassicalFPP.SectionFourTransfer

/-! The central compact weights in Lemma 4.4. -/

noncomputable section

namespace ClassicalFPP.SectionFour

/-- A strict upper level set of an antitone finite sequence is a prefix. -/
theorem upperLevel_card_iff {α : Type*} [LinearOrder α] {n : ℕ}
    (f : Fin n → α) (hf : Antitone f) (a : α) (i : Fin n) :
    a < f i ↔ i.val < (Finset.univ.filter (fun j ↦ a < f j)).card := by
  classical
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j ↦ a < f j) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans_le (hf (Finset.mem_Iic.mp hj))⟩
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    omega
  · intro hi
    by_contra hn
    have hsub : Finset.univ.filter (fun j ↦ a < f j) ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra hji
      have h := hf (le_of_not_gt hji)
      exact (not_lt_of_ge (h.trans (le_of_not_gt hn))) (Finset.mem_filter.mp hj).2
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    omega

/-- An antitone integral sequence bounded by one has precisely three
constant intervals. Empty intervals are permitted. -/
theorem ternary_weight_normal_form {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hb : ∀ i, -1 ≤ μ i ∧ μ i ≤ 1) :
    ∃ a b c : ℕ, a + b + c = n ∧
      ∀ i, μ i = if i.val < a then 1 else if i.val < a + b then 0 else -1 := by
  classical
  let a := (Finset.univ.filter fun i ↦ 0 < μ i).card
  let u := (Finset.univ.filter fun i ↦ -1 < μ i).card
  have hau : a ≤ u := Finset.card_le_card (by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩)
  have hun : u ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (fun i ↦ -1 < μ i) Finset.univ)
  refine ⟨a, u - a, n - u, by omega, ?_⟩
  intro i
  have hp := upperLevel_card_iff μ hμ 0 i
  have hn := upperLevel_card_iff μ hμ (-1) i
  have h := hb i
  change (0 < μ i ↔ i.val < a) at hp
  change (-1 < μ i ↔ i.val < u) at hn
  split_ifs <;> omega

/-- Duality reverses the compact highest weight and changes its sign. -/
def dualWeight {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) : ℤ := -μ i.rev

/-- The compact part of the central normal form in Lemma 4.4. -/
theorem central_weight_normal_form {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hb : ∀ i, -1 ≤ μ i ∧ μ i ≤ 1) :
    ∃ s j b : ℕ, 2 * s + j + b = n ∧
      ((∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) ∨
        ∀ i, dualWeight μ i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) := by
  obtain ⟨a, b, c, hn, hform⟩ := ternary_weight_normal_form μ hμ hb
  by_cases hca : c ≤ a
  · refine ⟨c, a - c, b, by omega, Or.inl ?_⟩
    intro i
    have he : c + (a - c) = a := by omega
    simpa only [he] using hform i
  · refine ⟨a, c - a, b, by omega, Or.inr ?_⟩
    intro i
    rw [dualWeight, hform i.rev]
    simp only [Fin.val_rev]
    have hi := i.isLt
    split_ifs <;> omega

/-- Strict content separation forces strict separation of the underlying
absolute sites. -/
theorem central_site_lt_exterior {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hi : |signedContent μ i| ≤ 1 / 2)
    (hj : 1 / 2 < |signedContent μ j|) :
    (site μ i).natAbs < (site μ j).natAbs := by
  rw [abs_signedContent] at hi hj
  by_contra hn
  have hm := absoluteContent_monotone μ hμ j i (le_of_not_gt hn)
  linarith

/-- The central-site bound of Lemma 4.4, with the central interval
specified by its actual multiset of sites. -/
theorem central_weight_bounds {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (central exterior : Multiset ℕ) (hcard : central.card = n + 1)
    (hsite : ∀ i, (site μ i).natAbs ∈ central)
    (hsep : ∀ i d, d ∈ exterior → (site μ i).natAbs < d)
    (hc : ∀ i, splitSymplecticContent (central + exterior) (site μ i).natAbs ≤ 1 / 2) :
    ∀ i, -1 ≤ μ i ∧ μ i ≤ 1 := by
  have hs (i : Fin (n + 1)) : site μ i = μ i + (n : ℤ) - 2 * i.val := by
    simp only [site, Nat.cast_add, Nat.cast_one]; ring
  exact splitSymplecticCentralWeight_bounds μ hμ central exterior hcard
    (by simpa only [hs] using hsite) (by simpa only [hs] using hsep)
    (by simpa only [hs] using hc)

theorem central_weight_bounds_all {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (central exterior : Multiset ℕ) (hcard : central.card = n)
    (hsite : ∀ i, (site μ i).natAbs ∈ central)
    (hsep : ∀ i d, d ∈ exterior → (site μ i).natAbs < d)
    (hc : ∀ i, splitSymplecticContent (central + exterior) (site μ i).natAbs ≤ 1 / 2) :
    ∀ i, -1 ≤ μ i ∧ μ i ≤ 1 := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n => exact central_weight_bounds μ hμ central exterior hcard hsite hsep hc

end ClassicalFPP.SectionFour
