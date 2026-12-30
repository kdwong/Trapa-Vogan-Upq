import SharedGK.Modules.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Shifted sites and the terminal compact wall in Lemma 5.1. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFive

/-- Coordinates of a dominant integral weight of `Sp(n)` are nonnegative. -/
abbrev Weight (n : ℕ) := Fin n → ℕ

/-- The coordinates of `α + 2ρ_c`, with indices starting at zero. -/
def site {n : ℕ} (α : Weight n) (i : Fin n) : ℕ := α i + 2 * (n - i.val)

def rowSites {n : ℕ} (α : Weight n) : Multiset ℕ := Finset.univ.val.map (site α)

def sites {p q : ℕ} (α : Weight p) (β : Weight q) : Multiset ℕ := rowSites α + rowSites β

/-- The untruncated content of Lemma 5.1, counting repeated sites. -/
def content (S : Multiset ℕ) (B : ℕ) : ℝ :=
  B - 1 - ((S.filter (· < B)).card : ℝ) - ((S.count B - 1 : ℕ) : ℝ) / 2

theorem site_spacing {n : ℕ} {α : Weight n} (hα : Antitone α)
    {i j : Fin n} (hij : i < j) : site α j + 2 ≤ site α i := by
  have := hα hij.le
  have := i.isLt
  have := j.isLt
  have : i.val < j.val := hij
  dsimp [site]
  omega

theorem site_injective {n : ℕ} {α : Weight n} (hα : Antitone α) :
    Function.Injective (site α) :=
  (show StrictAnti (site α) from fun _ _ h ↦ by have := site_spacing hα h; omega).injective

theorem row_count_le_one {n : ℕ} {α : Weight n} (hα : Antitone α) (B : ℕ) :
    (rowSites α).count B ≤ 1 := by
  exact Multiset.nodup_iff_count_le_one.mp
    (Multiset.Nodup.map (site_injective hα) Finset.univ.nodup) B

private theorem below_card {n : ℕ} (α : Weight n) (B : ℕ) :
    ((rowSites α).filter (· < B)).card = (Finset.univ.filter fun i ↦ site α i < B).card := by
  rw [rowSites, Multiset.filter_map, Multiset.card_map]
  rfl

theorem row_below_at_index {n : ℕ} {α : Weight n} (hα : Antitone α) (i : Fin n) :
    ((rowSites α).filter (· < site α i)).card = n - (i.val + 1) := by
  rw [below_card]
  have he : Finset.univ.filter (fun j ↦ site α j < site α i) = Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · intro h
      by_contra hn
      rcases (le_of_not_gt hn).eq_or_lt with rfl | hj
      · exact (lt_irrefl _ h)
      · have := site_spacing hα hj; omega
    · intro h
      have := site_spacing hα h
      omega
  rw [he, Fin.card_Ioi]
  omega

private theorem row_below_bound {n : ℕ} (α : Weight n) {B : ℕ} (hB : 0 < B) :
    2 * ((rowSites α).filter (· < B)).card < B := by
  rw [below_card]
  let T := Finset.univ.filter fun i ↦ site α i < B
  have hinj : Function.Injective (fun i : Fin n ↦ n - i.val) := by
    intro i j h
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    dsimp only at h
    omega
  have hsub : T.image (fun i ↦ n - i.val) ⊆ Finset.Icc 1 ((B - 1) / 2) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi := (Finset.mem_filter.mp hi).2
    have := i.isLt
    simp only [site] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc] at hc
  change 2 * T.card < B
  omega

private theorem row_below_at_site {n : ℕ} {α : Weight n} (hα : Antitone α) (i : Fin n) :
    2 * ((rowSites α).filter (· < site α i)).card + 2 ≤ site α i := by
  rw [below_card]
  have hsub : (Finset.univ.filter fun j ↦ site α j < site α i) ⊆ Finset.Ioi i := by
    intro j hj
    have hj := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Ioi.mpr (lt_of_not_ge fun h ↦ (not_lt_of_ge (by
      rcases h.eq_or_lt with rfl | h
      · rfl
      · have := site_spacing hα h; omega)) hj)
  have hc := Finset.card_le_card hsub
  rw [Fin.card_Ioi] at hc
  have := i.isLt
  simp only [site] at ⊢ hc
  omega

/-- Every quaternionic symplectic content is at least one half. -/
theorem content_ge_half {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) {B : ℕ} (hB : B ∈ sites α β) :
    1 / 2 ≤ content (sites α β) B := by
  have hcount : 1 ≤ (sites α β).count B := Multiset.one_le_count_iff_mem.mpr hB
  have hA := row_count_le_one hα B
  have hD := row_count_le_one hβ B
  have hbound : 2 * ((sites α β).filter (· < B)).card + (sites α β).count B ≤ 2 * B - 2 := by
    simp only [sites, Multiset.filter_add, Multiset.card_add, Multiset.count_add] at hB hcount ⊢
    have hpos : 0 < B := by
      rcases Multiset.mem_add.mp hB with h | h <;>
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h <;>
        have := i.isLt <;> dsimp [site] <;> omega
    have h₁ := row_below_bound α hpos
    have h₂ := row_below_bound β hpos
    by_cases ha : B ∈ rowSites α
    · obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp ha
      have h₃ := hi ▸ row_below_at_site hα i
      by_cases hb : B ∈ rowSites β
      · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hb
        have h₄ := hj ▸ row_below_at_site hβ j
        omega
      · have := Multiset.count_eq_zero.mpr hb; omega
    · obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp ((Multiset.mem_add.mp hB).resolve_left ha)
      have h₃ := hj ▸ row_below_at_site hβ j
      have := Multiset.count_eq_zero.mpr ha
      omega
  have hc : ((sites α β).count B - 1 : ℕ) + 1 = (sites α β).count B := by omega
  have hh : (2 : ℝ) * ((sites α β).filter (· < B)).card + (sites α β).count B + 2 ≤ 2 * (B : ℝ) := by
    exact_mod_cast (show 2 * ((sites α β).filter (· < B)).card + (sites α β).count B + 2 ≤ 2 * B by omega)
  have hc' : (((sites α β).count B - 1 : ℕ) : ℝ) + 1 = (sites α β).count B := by exact_mod_cast hc
  dsimp [content]
  linarith

/-- A terminal zero has content one half if the other row also ends in zero,
and content one otherwise. -/
theorem terminal_content {p q : ℕ} {α : Weight (p + 1)} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hz : α (Fin.last p) = 0) :
    content (sites α β) 2 = if 2 ∈ rowSites β then 1 / 2 else 1 := by
  have hlow (n : ℕ) (γ : Weight n) : ∀ x ∈ rowSites γ, 2 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    have := i.isLt
    dsimp [site]
    omega
  have hf : (sites α β).filter (· < 2) = 0 := Multiset.filter_eq_nil.mpr fun x hx ↦ by
    rcases Multiset.mem_add.mp hx with hx | hx <;> have := hlow _ _ x hx <;> omega
  have ha : (rowSites α).count 2 = 1 := by
    have hm : 2 ∈ rowSites α := Multiset.mem_map.mpr
      ⟨Fin.last p, Finset.mem_val.mpr (Finset.mem_univ _), by simp [site, hz]⟩
    have := Multiset.one_le_count_iff_mem.mpr hm
    have := row_count_le_one hα 2
    omega
  have hb := row_count_le_one hβ 2
  unfold content
  rw [hf]
  simp only [Multiset.card_zero, Nat.cast_zero, sub_zero]
  rw [show (sites α β).count 2 = 1 + (rowSites β).count 2 by simp only [sites, Multiset.count_add, ha]]
  change (2 : ℝ) - 1 - (((1 + (rowSites β).count 2 - 1 : ℕ) : ℝ)) / 2 = _
  split_ifs with h
  · have := Multiset.one_le_count_iff_mem.mpr h
    have he : (rowSites β).count 2 = 1 := by omega
    norm_num [he]
  · norm_num [Multiset.count_eq_zero.mpr h]

end ClassicalFPP.SectionFive
