import ClassicalFPP.SectionFiveContents
import Mathlib.Tactic.Ring

/-! The orthogonal shifted sites and the raw and truncated contents of Lemma 6.1.
An additional common half-integral shift is represented by subtracting that
shift from the parameter `κ` in `rawContent`. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionSix

abbrev Weight (n : ℕ) := Fin n → ℕ

/-- The coordinates of `α + 2ρ_c` on a row of dimension `2n+ε`. -/
def site {n : ℕ} (α : Weight n) (ε : ℕ) (i : Fin n) : ℕ :=
  α i + 2 * (n - (i.val + 1)) + ε

def rowSites {n : ℕ} (α : Weight n) (ε : ℕ) : Multiset ℕ :=
  Finset.univ.val.map (site α ε)

def sites {p q : ℕ} (α : Weight p) (β : Weight q) (ε δ : ℕ) : Multiset ℕ :=
  rowSites α ε + rowSites β δ

/-- The untruncated content; for integral rows `κ=(ε+δ)/2`. -/
def rawContent (S : Multiset ℕ) (κ : ℝ) (B : ℕ) : ℝ :=
  B - κ - ((S.filter (· < B)).card : ℝ) - ((S.count B - 1 : ℕ) : ℝ) / 2

def content (S : Multiset ℕ) (κ : ℝ) (B : ℕ) : ℝ := max 0 (rawContent S κ B)

theorem site_spacing {n ε : ℕ} {α : Weight n} (hα : Antitone α)
    {i j : Fin n} (hij : i < j) : site α ε j + 2 ≤ site α ε i := by
  have := hα hij.le
  have := i.isLt
  have := j.isLt
  have : i.val < j.val := hij
  dsimp [site]
  omega

theorem site_injective {n ε : ℕ} {α : Weight n} (hα : Antitone α) :
    Function.Injective (site α ε) :=
  (show StrictAnti (site α ε) from fun _ _ h ↦ by have := site_spacing (ε := ε) hα h; omega).injective

theorem row_count_le_one {n ε : ℕ} {α : Weight n} (hα : Antitone α) (B : ℕ) :
    (rowSites α ε).count B ≤ 1 := by
  exact Multiset.nodup_iff_count_le_one.mp
    (Multiset.Nodup.map (site_injective hα) Finset.univ.nodup) B

theorem count_le_two {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (B : ℕ) :
    (sites α β ε δ).count B ≤ 2 := by
  have := row_count_le_one (ε := ε) hα B
  have := row_count_le_one (ε := δ) hβ B
  simp only [sites, Multiset.count_add]
  omega

theorem row_below_at_index {n ε : ℕ} {α : Weight n} (hα : Antitone α) (i : Fin n) :
    ((rowSites α ε).filter (· < site α ε i)).card = n - (i.val + 1) := by
  rw [rowSites, Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter (fun j ↦ site α ε j < site α ε i)).card = _
  have he : Finset.univ.filter (fun j ↦ site α ε j < site α ε i) = Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · intro h
      by_contra hn
      rcases (le_of_not_gt hn).eq_or_lt with rfl | hj
      · exact (lt_irrefl _ h)
      · have := site_spacing (ε := ε) hα hj; omega
    · intro h
      have := site_spacing (ε := ε) hα h
      omega
  rw [he, Fin.card_Ioi]
  omega

theorem content_nonneg (S : Multiset ℕ) (κ : ℝ) (B : ℕ) : 0 ≤ content S κ B :=
  le_max_left _ _

theorem content_zero (S : Multiset ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : content S κ 0 = 0 := by
  apply max_eq_left
  have := Nat.cast_nonneg (α := ℝ) (S.filter (· < 0)).card
  have := Nat.cast_nonneg (α := ℝ) (S.count 0 - 1)
  dsimp [rawContent]
  push_cast
  linarith

theorem common_unitary_shift (a b ε δ : ℝ) :
    (a - 1 + ε) + (b + δ) = a + b - 1 + ε + δ ∧
      (b - 1 + δ) + (a + ε) = a + b - 1 + ε + δ := by
  constructor <;> ring

theorem folded_sites {n ε : ℕ} (α : Weight n) (i : Fin n) :
    ((α i : ℝ) + n - 1 + ε) + ((n : ℝ) - 1 - 2 * i.val) = (site α ε i : ℝ) := by
  have hi : i.val + 1 ≤ n := i.isLt
  simp only [site, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hi]
  push_cast
  ring

/-- The untruncated content for the same sites in the unitary root system. -/
def unitaryRawContent (S : Multiset ℕ) (B : ℕ) : ℝ :=
  B + ((S.card : ℝ) - 1) / 2 - ((S.filter (· < B)).card : ℝ) -
    ((S.count B - 1 : ℕ) : ℝ) / 2

theorem unitary_rawContent_shift {p q ε δ : ℕ} (α : Weight p) (β : Weight q) (B : ℕ) :
    unitaryRawContent (sites α β ε δ) B =
      rawContent (sites α β ε δ) (((ε : ℝ) + δ) / 2) B +
        ((p : ℝ) + q - 1 + ε + δ) / 2 := by
  have hc : (sites α β ε δ).card = p + q := by
    simp [sites, rowSites]
  dsimp [unitaryRawContent, rawContent]
  rw [hc]
  push_cast
  ring

theorem rawContent_twist (S : Multiset ℕ) (κ t : ℝ) (B : ℕ) :
    rawContent S (κ - t) B = rawContent S κ B + t := by
  dsimp [rawContent]
  ring

/-- The exact terminal-zero formula, with the other row counted with multiplicity. -/
theorem terminal_rawContent {p q ε δ : ℕ} {α : Weight (p + 1)} {β : Weight q}
    (hα : Antitone α) (hz : α (Fin.last p) = 0) (κ : ℝ) :
    rawContent (sites α β ε δ) κ ε =
      (ε : ℝ) - κ - ((rowSites β δ).filter (· < ε)).card -
        ((rowSites β δ).count ε : ℝ) / 2 := by
  have hs : site α ε (Fin.last p) = ε := by simp [site, hz]
  have ha : (rowSites α ε).count ε = 1 := by
    have hm : ε ∈ rowSites α ε := Multiset.mem_map.mpr
      ⟨Fin.last p, Finset.mem_val.mpr (Finset.mem_univ _), hs⟩
    have := Multiset.one_le_count_iff_mem.mpr hm
    have := row_count_le_one (ε := ε) hα ε
    omega
  have hb : ((rowSites α ε).filter (· < ε)).card = 0 := by
    have he := row_below_at_index (ε := ε) hα (Fin.last p)
    simpa only [hs, Fin.val_last, Nat.sub_self] using he
  simp only [rawContent, sites, Multiset.filter_add, Multiset.card_add,
    Multiset.count_add, hb, ha, zero_add, Nat.add_sub_cancel_left]

/-- A terminal odd-row zero has positive content only at a single site one
in mixed parity, and its content is then exactly one half. -/
theorem terminal_odd_positive {p q δ : ℕ} {α : Weight (p + 1)} {β : Weight q}
    (hα : Antitone α) (hz : α (Fin.last p) = 0) (hδ : δ ≤ 1)
    (hc : 0 < content (sites α β 1 δ) ((1 + (δ : ℝ)) / 2) 1) :
    δ = 0 ∧ ((rowSites β δ).filter (· < 1)).card = 0 ∧
      (rowSites β δ).count 1 = 0 ∧
      content (sites α β 1 δ) ((1 + (δ : ℝ)) / 2) 1 = 1 / 2 := by
  have hr : 0 < rawContent (sites α β 1 δ) ((1 + (δ : ℝ)) / 2) 1 :=
    (lt_max_iff.mp hc).resolve_left (lt_irrefl _)
  rw [terminal_rawContent hα hz] at hr
  have ha := Nat.cast_nonneg (α := ℝ) ((rowSites β δ).filter (· < 1)).card
  have hb := Nat.cast_nonneg (α := ℝ) ((rowSites β δ).count 1)
  have hd : δ = 0 := by
    by_contra hn
    have he : δ = 1 := by omega
    have he' : (δ : ℝ) = 1 := by exact_mod_cast he
    rw [he'] at hr
    norm_num only [Nat.cast_one] at hr
    linarith
  have hlow : ((rowSites β δ).filter (· < 1)).card = 0 := by
    have he : (((rowSites β δ).filter (· < 1)).card : ℝ) < 1 := by
      have he' : (δ : ℝ) = 0 := by exact_mod_cast hd
      rw [he'] at hr
      norm_num only [Nat.cast_one] at hr
      linarith
    exact_mod_cast (show ((rowSites β δ).filter (· < 1)).card = 0 by
      have : ((rowSites β δ).filter (· < 1)).card < 1 := by exact_mod_cast he
      omega)
  have hcount : (rowSites β δ).count 1 = 0 := by
    have he : ((rowSites β δ).count 1 : ℝ) < 1 := by
      rw [hlow] at hr
      norm_num only [Nat.cast_one, Nat.cast_zero] at hr
      linarith [Nat.cast_nonneg (α := ℝ) δ]
    have : (rowSites β δ).count 1 < 1 := by exact_mod_cast he
    omega
  refine ⟨hd, hlow, hcount, ?_⟩
  dsimp only [content]
  rw [terminal_rawContent hα hz]
  rw [hlow, hcount]
  norm_num [hd]

end ClassicalFPP.SectionSix
