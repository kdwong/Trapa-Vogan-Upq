import ClassicalFPP.SectionSixSites
import Mathlib.Data.Multiset.Range

/-! The retained contents computed on the original two compact rows. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def zeroSites (u ε : ℕ) : Multiset ℕ := (Multiset.range u).map (fun i ↦ 2 * i + ε)

theorem zeroSites_succ (u ε : ℕ) : zeroSites (u + 1) ε = (2 * u + ε) ::ₘ zeroSites u ε := by
  simp [zeroSites]

theorem zeroSites_lower {u ε B : ℕ} (hB : B ∈ zeroSites u ε) : B < 2 * u + ε := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hB
  have hi := Multiset.mem_range.mp hi
  omega

/-- In a complete zero string the count below a site, with half the
endpoint multiplicity, equals half its displacement from the initial site. -/
theorem zeroSites_balance {u ε B : ℕ} (hε : ε ≤ 1) (hB : B < 2 * u + ε) :
    2 * ((zeroSites u ε).filter (· < B)).card + (zeroSites u ε).count B + ε = B + 1 := by
  induction u with
  | zero => simp only [zeroSites, Multiset.range_zero, Multiset.map_zero, Multiset.filter_zero,
      Multiset.card_zero, Multiset.count_zero, mul_zero, zero_add]
            omega
  | succ u ih =>
    by_cases hlt : B < 2 * u + ε
    · rw [zeroSites_succ, Multiset.filter_cons_of_neg _ (by omega),
        Multiset.count_cons_of_ne (by omega)]
      exact ih hlt
    have hfilter : (zeroSites u ε).filter (· < B) = zeroSites u ε :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by have := zeroSites_lower hx; omega
    have hcount : (zeroSites u ε).count B = 0 := Multiset.count_eq_zero.mpr fun hx ↦ by
      have := zeroSites_lower hx
      omega
    have hcard : (zeroSites u ε).card = u := by simp [zeroSites]
    by_cases he : B = 2 * u + ε
    · rw [zeroSites_succ, Multiset.filter_cons_of_neg _ (by omega), hfilter,
        show 2 * u + ε = B from he.symm, Multiset.count_cons_self, hcount, hcard]
      omega
    · have hstep : B = 2 * u + ε + 1 := by omega
      rw [zeroSites_succ, Multiset.filter_cons_of_pos _ (by omega), Multiset.card_cons,
        Multiset.count_cons_of_ne (by omega), hcount, hfilter, hcard]
      omega

theorem zero_rowSites (u ε : ℕ) : rowSites (0 : Weight u) ε = zeroSites u ε := by
  have he : site (0 : Weight u) ε = (fun i : Fin u ↦ 2 * i.val + ε) ∘ Fin.revPerm := by
    funext i
    have := i.isLt
    simp only [site, Pi.zero_apply, zero_add, Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
  have hval : Finset.univ.val.map (fun i : Fin u ↦ i.val) = Multiset.range u := by
    change ((Finset.univ : Finset (Fin u)).map Fin.valEmbedding).val = (Finset.range u).val
    rw [Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [rowSites, he, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  change Finset.univ.val.map ((fun i : ℕ ↦ 2 * i + ε) ∘ (fun i : Fin u ↦ i.val)) = _
  rw [← Multiset.map_map, hval]
  rfl

theorem original_zero_tail_counts {p ε B : ℕ} {α : Weight p} (hα : Antitone α)
    (hε : ε ≤ 1) (hB : B < 2 * zeroLength α + ε) :
    2 * ((rowSites α ε).filter (· < B)).card + (rowSites α ε).count B + ε = B + 1 := by
  have hp (x) (hx : x ∈ prefixSites α ε (zeroLength α)) : B < x := by
    have := prefix_zero_tail_lower hα hx
    omega
  have hf : (prefixSites α ε (zeroLength α)).filter (· < B) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ (hp x hx).asymm
  have hc : (prefixSites α ε (zeroLength α)).count B = 0 :=
    Multiset.count_eq_zero.mpr fun hx ↦ (lt_irrefl _) (hp B hx)
  have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
  rw [rowSites_split α (SectionFive.zeroLength_le α), hz, zero_rowSites,
    Multiset.filter_add, Multiset.card_add, Multiset.count_add, hf, hc]
  simpa only [Multiset.card_zero, zero_add] using zeroSites_balance hε hB

/-- Every retained second-row raw content is `(k-1)/2`, where `k` is its
original compact coordinate. This includes every parity and a zero coordinate. -/
theorem retained_second_rawContent {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (i : Fin q)
    (hcut : site β δ i < 2 * zeroLength α + ε) :
    rawContent (sites α β ε δ) (((ε : ℝ) + δ) / 2) (site β δ i) = ((β i : ℝ) - 1) / 2 := by
  have hbalance := original_zero_tail_counts hα hε hcut
  have hbalance' :
      (2 : ℝ) * ((rowSites α ε).filter (· < site β δ i)).card +
        (rowSites α ε).count (site β δ i) + ε = (site β δ i : ℝ) + 1 := by
    exact_mod_cast hbalance
  have hbelow := row_below_at_index (ε := δ) hβ i
  have hown : (rowSites β δ).count (site β δ i) = 1 := by
    have hm : site β δ i ∈ rowSites β δ :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
    have := Multiset.one_le_count_iff_mem.mpr hm
    have := row_count_le_one (ε := δ) hβ (site β δ i)
    omega
  have hs : (site β δ i : ℝ) = (β i : ℝ) + 2 * ((q - (i.val + 1) : ℕ) : ℝ) + δ := by
    simp only [site, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  dsimp [rawContent, sites]
  rw [Multiset.filter_add, Multiset.card_add, Multiset.count_add, hbelow, hown,
    Nat.add_sub_cancel, Nat.cast_add]
  linarith

theorem retained_second_content {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (i : Fin q)
    (hcut : site β δ i < 2 * zeroLength α + ε) :
    content (sites α β ε δ) (((ε : ℝ) + δ) / 2) (site β δ i) =
      max 0 (((β i : ℝ) - 1) / 2) := by
  unfold content
  rw [retained_second_rawContent hα hβ hε i hcut]

theorem row_sites_not_consecutive {n ε B : ℕ} {α : Weight n} (hα : Antitone α)
    (hB : B ∈ rowSites α ε) : B + 1 ∉ rowSites α ε := by
  intro hC
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hB
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hC
  rcases lt_trichotomy i j with h | rfl | h
  · have := site_spacing (ε := ε) hα h; omega
  · omega
  · have := site_spacing (ε := ε) hα h; omega

theorem adjacent_singleton_rawContent (S : Multiset ℕ) (κ : ℝ) {B : ℕ}
    (hB : S.count B = 1) (hC : S.count (B + 1) = 1) :
    rawContent S κ B = rawContent S κ (B + 1) := by
  have hf : S.filter (· < B) + S.filter (fun x ↦ B = x) = S.filter (· < B + 1) := by
    have hn : S.filter (fun x ↦ x < B ∧ B = x) = 0 :=
      Multiset.filter_eq_nil.mpr fun x _ hx ↦ by omega
    rw [Multiset.filter_add_filter, hn, add_zero]
    apply Multiset.filter_congr
    intro x _
    omega
  have hc : (S.filter (· < B)).card + S.count B = (S.filter (· < B + 1)).card := by
    rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add, hf]
  have hc' : ((S.filter (· < B)).card : ℝ) + 1 = (S.filter (· < B + 1)).card := by
    rw [hB] at hc
    exact_mod_cast hc
  dsimp [rawContent]
  rw [hB, hC]
  push_cast
  linarith

/-- Each positive retained second-row site is paired with an actual site
of the first zero string, either equal to it or one below it. Both original
raw contents are `(k-1)/2`. -/
theorem retained_pair_rawContent {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (i : Fin q)
    (hpos : 1 ≤ β i) (hcut : site β δ i < 2 * zeroLength α + ε) :
    ∃ B ∈ rowSites α ε,
      (site β δ i = B ∨ site β δ i = B + 1) ∧
      rawContent (sites α β ε δ) (((ε : ℝ) + δ) / 2) B = ((β i : ℝ) - 1) / 2 := by
  let X := site β δ i
  let t := (X - ε) / 2
  let B := 2 * t + ε
  have hX : ε ≤ X := by dsimp [X, site]; omega
  have he : X = B ∨ X = B + 1 := by
    have := Nat.mod_add_div (X - ε) 2
    have := Nat.mod_lt (X - ε) (by decide : 0 < 2)
    dsimp [B, t]
    omega
  have ht : t < zeroLength α := by
    change X < 2 * zeroLength α + ε at hcut
    rcases he with he | he <;> dsimp [B] at he <;> omega
  have hB : B ∈ rowSites α ε := by
    rw [rowSites_split α (SectionFive.zeroLength_le α)]
    have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
    rw [hz, zero_rowSites]
    apply Multiset.mem_add.mpr
    exact Or.inr (Multiset.mem_map.mpr ⟨t, Multiset.mem_range.mpr ht, rfl⟩)
  refine ⟨B, hB, he, ?_⟩
  have hr := retained_second_rawContent hα hβ hε i hcut
  change rawContent (sites α β ε δ) (((ε : ℝ) + δ) / 2) X = _ at hr
  rcases he with he | he
  · simpa only [he] using hr
  · have hBX : B + 1 ∈ rowSites β δ := by
      rw [← he]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
    have hnotA := row_sites_not_consecutive hα hB
    have hnotB : B ∉ rowSites β δ := fun h ↦ row_sites_not_consecutive hβ h hBX
    have hcntA : (rowSites α ε).count B = 1 := by
      have := Multiset.one_le_count_iff_mem.mpr hB
      have := row_count_le_one (ε := ε) hα B
      omega
    have hcntB : (rowSites β δ).count (B + 1) = 1 := by
      have := Multiset.one_le_count_iff_mem.mpr hBX
      have := row_count_le_one (ε := δ) hβ (B + 1)
      omega
    have hc₀ : (sites α β ε δ).count B = 1 := by
      simp [sites, hcntA, Multiset.count_eq_zero.mpr hnotB]
    have hc₁ : (sites α β ε δ).count (B + 1) = 1 := by
      simp [sites, hcntB, Multiset.count_eq_zero.mpr hnotA]
    rw [adjacent_singleton_rawContent _ _ hc₀ hc₁, ← he]
    exact hr

end ClassicalFPP.SectionSix
