import ClassicalFPP.SectionFourTransfer
import Mathlib.Order.Fin.Basic

/-! The outer row inequalities imply both ambient horizontal-strip
conditions in Lemma 4.2. -/

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

def raisedPair {n : ℕ} (μ : Fin n → ℤ) (i j : Fin n) : Fin n → ℤ :=
  fun a ↦ μ a + (if a = i then 1 else 0) + (if a = j then 1 else 0)

def loweredPair {n : ℕ} (μ : Fin n → ℤ) (i j : Fin n) : Fin n → ℤ :=
  fun a ↦ μ a - (if a = i then 1 else 0) - (if a = j then 1 else 0)

/-- Dominance within each of the original two rows of signed sites. -/
def IsFoldedRowDominant {n : ℕ} (μ ν : Fin n → ℤ) : Prop :=
  AntitoneOn ν {a | 0 < site μ a} ∧ AntitoneOn ν {a | site μ a ≤ 0}

theorem site_pos_of_signedContent_pos {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : 0 < signedContent μ i) : 0 < site μ i := by
  by_contra h
  rw [signedContent_of_nonpos μ i (le_of_not_gt h)] at hi
  have hz : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := le_max_left _ _
  linarith

theorem site_neg_of_signedContent_neg {n : ℕ} (μ : Fin n → ℤ) (i : Fin n)
    (hi : signedContent μ i < 0) : site μ i < 0 := by
  by_contra h
  rw [signedContent_of_nonneg μ i (le_of_not_gt h)] at hi
  have hz : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := le_max_left _ _
  linarith

theorem junction_equal_weights_contents_zero {n : ℕ} (μ : Fin (n + 1) → ℤ) (a : Fin n)
    (hp : 0 < site μ a.castSucc) (hn : site μ a.succ ≤ 0)
    (heq : μ a.castSucc = μ a.succ) :
    signedContent μ a.castSucc = 0 ∧ signedContent μ a.succ = 0 := by
  have hb := Int.natCast_natAbs (site μ a.castSucc)
  have he := Int.natCast_natAbs (site μ a.succ)
  rw [abs_of_pos hp] at hb
  rw [abs_of_nonpos hn] at he
  have hs : (site μ a.castSucc).natAbs + (site μ a.succ).natAbs = 2 := by
    have hsites : site μ a.castSucc - site μ a.succ = 2 := by
      simp only [site, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      omega
    omega
  have hpos : 1 ≤ (site μ a.castSucc).natAbs := Int.natAbs_pos.mpr (ne_of_gt hp)
  have hz := (splitSymplecticContent_junction_small (absoluteSites μ) hpos
    (site_mem_absoluteSites μ a.succ)).1 hs
  rw [signedContent_of_nonneg μ _ hp.le, signedContent_of_nonpos μ _ hn, hz.1, hz.2, neg_zero]
  exact ⟨rfl, rfl⟩

theorem junction_nonzero_content_gap {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (a : Fin n) (hp : 0 < site μ a.castSucc)
    (hn : site μ a.succ ≤ 0)
    (hne : signedContent μ a.castSucc ≠ 0 ∨ signedContent μ a.succ ≠ 0) :
    1 ≤ μ a.castSucc - μ a.succ := by
  have hd := hμ (Fin.castSucc_le_succ a)
  by_contra h
  have heq : μ a.castSucc = μ a.succ := by omega
  have hz := junction_equal_weights_contents_zero μ a hp hn heq
  exact hne.elim (fun h ↦ h hz.1) (fun h ↦ h hz.2)

theorem raisedPair_dominant_of_outer_rows {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1))
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (raisedPair μ i j)) : Antitone (raisedPair μ i j) := by
  have hip := site_pos_of_signedContent_pos μ i hp
  have hjn := site_neg_of_signedContent_neg μ j hn
  apply Fin.antitone_iff_succ_le.mpr
  intro a
  have hspacing := site_spacing μ hμ (show a.castSucc < a.succ from Fin.castSucc_lt_succ)
  by_cases hl : 0 < site μ a.succ
  · exact hrows.1 (by change 0 < site μ a.castSucc; omega) hl (Fin.castSucc_le_succ a)
  by_cases hu : site μ a.castSucc ≤ 0
  · exact hrows.2 hu (by change site μ a.succ ≤ 0; omega) (Fin.castSucc_le_succ a)
  have hupper : 0 < site μ a.castSucc := lt_of_not_ge hu
  have hlower : site μ a.succ ≤ 0 := le_of_not_gt hl
  have huj : a.castSucc ≠ j := by intro h; rw [h] at hupper; omega
  have hli : a.succ ≠ i := by intro h; rw [h] at hlower; omega
  have hd := hμ (Fin.castSucc_le_succ a)
  by_cases hlj : a.succ = j
  · by_cases hui : a.castSucc = i
    · rw [hui, hlj] at hd
      simp only [raisedPair, hui, hlj, hli, huj, if_true, if_false, add_zero]
      omega
    · have hgap := junction_nonzero_content_gap μ hμ a hupper hlower
        (Or.inr (by rw [hlj]; exact ne_of_lt hn))
      rw [hlj] at hgap
      simp only [raisedPair, hlj, hui, hli, huj, if_true, if_false, add_zero]
      omega
  · simp only [raisedPair, hlj, hli, huj, if_false, add_zero]
    split_ifs <;> omega

theorem loweredPair_dominant_of_outer_rows {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1))
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (loweredPair μ i j)) : Antitone (loweredPair μ i j) := by
  have hip := site_pos_of_signedContent_pos μ i hp
  have hjn := site_neg_of_signedContent_neg μ j hn
  apply Fin.antitone_iff_succ_le.mpr
  intro a
  have hspacing := site_spacing μ hμ (show a.castSucc < a.succ from Fin.castSucc_lt_succ)
  by_cases hl : 0 < site μ a.succ
  · exact hrows.1 (by change 0 < site μ a.castSucc; omega) hl (Fin.castSucc_le_succ a)
  by_cases hu : site μ a.castSucc ≤ 0
  · exact hrows.2 hu (by change site μ a.succ ≤ 0; omega) (Fin.castSucc_le_succ a)
  have hupper : 0 < site μ a.castSucc := lt_of_not_ge hu
  have hlower : site μ a.succ ≤ 0 := le_of_not_gt hl
  have huj : a.castSucc ≠ j := by intro h; rw [h] at hupper; omega
  have hli : a.succ ≠ i := by intro h; rw [h] at hlower; omega
  have hd := hμ (Fin.castSucc_le_succ a)
  by_cases hui : a.castSucc = i
  · by_cases hlj : a.succ = j
    · rw [hui, hlj] at hd
      simp only [loweredPair, hui, hlj, hli, huj, if_true, if_false, sub_zero]
      omega
    · have hgap := junction_nonzero_content_gap μ hμ a hupper hlower
        (Or.inl (by rw [hui]; exact ne_of_gt hp))
      rw [hui] at hgap
      simp only [loweredPair, hlj, hui, hli, huj, if_true, if_false, sub_zero]
      omega
  · simp only [loweredPair, hui, hli, huj, if_false, sub_zero]
    split_ifs <;> omega

theorem raisedPair_changed_rows_strict {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hdom : Antitone (raisedPair μ i j)) : μ j < μ i := by
  by_cases ha : j.val = i.val + 1
  · let a : Fin n := ⟨i.val, by have := j.isLt; omega⟩
    have hai : a.castSucc = i := Fin.ext rfl
    have haj : a.succ = j := Fin.ext (by simpa [a] using ha.symm)
    have hg := junction_nonzero_contents_gap μ hμ a (by simpa [hai] using hp) (by simpa [haj] using hn)
    rw [hai, haj] at hg
    omega
  · let a : Fin (n + 1) := ⟨j.val - 1, by omega⟩
    have hia : i < a := by change i.val < j.val - 1; omega
    have haj : a < j := by change j.val - 1 < j.val; omega
    have hd := hdom haj.le
    have hm := hμ hia.le
    simp only [raisedPair, (ne_of_gt hia), haj.ne, hij.ne.symm, if_false, if_true, add_zero] at hd
    omega

theorem loweredPair_changed_rows_strict {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hdom : Antitone (loweredPair μ i j)) : μ j < μ i := by
  by_cases ha : j.val = i.val + 1
  · let a : Fin n := ⟨i.val, by have := j.isLt; omega⟩
    have hai : a.castSucc = i := Fin.ext rfl
    have haj : a.succ = j := Fin.ext (by simpa [a] using ha.symm)
    have hg := junction_nonzero_contents_gap μ hμ a (by simpa [hai] using hp) (by simpa [haj] using hn)
    rw [hai, haj] at hg
    omega
  · let a : Fin (n + 1) := ⟨i.val + 1, by have := j.isLt; omega⟩
    have hia : i < a := by change i.val < i.val + 1; omega
    have haj : a < j := by change i.val + 1 < j.val; omega
    have hd := hdom hia.le
    have hm := hμ haj.le
    simp only [loweredPair, (ne_of_gt hia), haj.ne, hij.ne, if_false, if_true, sub_zero] at hd
    omega

theorem raisedPair_horizontal_of_outer_rows {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (raisedPair μ i j)) :
    IsHorizontalTwoStrip μ (raisedPair μ i j) := by
  have hd := raisedPair_dominant_of_outer_rows μ hμ i j hp hn hrows
  exact horizontalTwoStrip_of_two_increases μ hμ i j hij hd
    (raisedPair_changed_rows_strict μ hμ i j hij hp hn hd)

theorem loweredPair_horizontal_of_outer_rows {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (loweredPair μ i j)) :
    IsHorizontalTwoStrip (loweredPair μ i j) μ := by
  have hd := loweredPair_dominant_of_outer_rows μ hμ i j hp hn hrows
  have hs := loweredPair_changed_rows_strict μ hμ i j hij hp hn hd
  have hrestore : (fun a ↦ loweredPair μ i j a + (if a = i then 1 else 0) +
      (if a = j then 1 else 0)) = μ := by
    funext a
    simp only [loweredPair]
    ring
  have hstrict : loweredPair μ i j j < loweredPair μ i j i := by
    simp only [loweredPair, if_true, if_neg hij.ne, if_neg hij.ne.symm, sub_zero]
    omega
  have ht := horizontalTwoStrip_of_two_increases (loweredPair μ i j) hd i j hij
    (by simpa only [hrestore] using hμ) hstrict
  simpa only [hrestore] using ht

theorem raisedPair_horizontal_all_ranks {n : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ) (i j : Fin n) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (raisedPair μ i j)) :
    IsHorizontalTwoStrip μ (raisedPair μ i j) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact raisedPair_horizontal_of_outer_rows μ hμ i j hij hp hn hrows

theorem loweredPair_horizontal_all_ranks {n : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ) (i j : Fin n) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (loweredPair μ i j)) :
    IsHorizontalTwoStrip (loweredPair μ i j) μ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact loweredPair_horizontal_of_outer_rows μ hμ i j hij hp hn hrows

end ClassicalFPP.SectionFour
