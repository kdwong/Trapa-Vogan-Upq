import ClassicalFPP.SectionFiveContents
import ClassicalFPP.SplitSymplecticPlateau

/-! Residual contents and the discrete norm comparison in Proposition 5.2. -/

noncomputable section
open scoped Classical BigOperators

namespace ClassicalFPP.SectionFive

/-- The sites in a terminal string of zero compact coordinates. -/
def tailSites (b : ℕ) : Multiset ℕ := Finset.univ.val.map (fun i : Fin b ↦ 2 * (i.val + 1))

private theorem tails_card (b : ℕ) : (tailSites b + tailSites b).card = 2 * b := by
  simp [tailSites, two_mul]

private theorem tails_bound (b : ℕ) : ∀ x ∈ tailSites b + tailSites b, x ≤ 2 * b + 1 := by
  intro x hx
  have hx : x ∈ tailSites b := by simpa only [Multiset.mem_add, or_self] using hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
  have := i.isLt
  omega

/-- Here `P=a-b`, the positions `r` enumerate the retained nonzero sites,
and `e` records their parity. -/
def residualSites {R : ℕ} (b P : ℕ) (r e : Fin R → ℕ) (exterior : Multiset ℕ) : Multiset ℕ :=
  tailSites b + tailSites b +
    Finset.univ.val.map (fun j : Fin P ↦ 2 * b + 2 * (j.val + 1)) +
    Finset.univ.val.map (fun i ↦ 2 * b + 2 * r i + e i) + exterior

/-- The compact weight on a retained quaternionic line, in increasing order. -/
def lineWeight {R : ℕ} (r e : Fin R → ℕ) (i : Fin R) : ℕ := 2 * (r i - (i.val + 1)) + e i

theorem position_bounds {P R : ℕ} (r : Fin R → ℕ) (hr : StrictMono r)
    (h₀ : ∀ i, 1 ≤ r i) (hP : ∀ i, r i ≤ P) :
    R ≤ P ∧ ∀ i, i.val + 1 ≤ r i ∧ r i ≤ i.val + 1 + (P - R) := by
  cases R with
  | zero => simp
  | succ R =>
    have hm : Monotone (fun i ↦ (r i : ℤ) - i.val) :=
      Fin.monotone_iff_le_succ.mpr fun i ↦ by
        have := hr (Fin.castSucc_lt_succ (i := i))
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
    have hfirst := h₀ 0
    have hlast := hP (Fin.last R)
    have hall := hm (Fin.zero_le (Fin.last R))
    simp only [Fin.val_zero, Fin.val_last] at hall
    refine ⟨by omega, fun i ↦ ?_⟩
    have hi₀ := hm (Fin.zero_le i)
    have hi₁ := hm (Fin.le_last i)
    simp only [Fin.val_zero, Fin.val_last] at hi₀ hi₁
    constructor <;> omega

theorem lineWeight_bounds {P R : ℕ} (r e : Fin R → ℕ) (hr : StrictMono r)
    (h₀ : ∀ i, 1 ≤ r i) (hP : ∀ i, r i ≤ P) (he : ∀ i, e i ≤ 1)
    (hpositive : ∀ i, i.val + 1 < r i ∨ e i = 1) (i : Fin R) :
    1 ≤ lineWeight r e i ∧ lineWeight r e i ≤ 2 * (P - R) + 1 := by
  obtain ⟨_, hb⟩ := position_bounds r hr h₀ hP
  have := hb i
  have := he i
  have := hpositive i
  dsimp [lineWeight]
  omega

theorem residual_pair_contents {P R : ℕ} (b : ℕ) (r e : Fin R → ℕ)
    (exterior : Multiset ℕ) (hr : StrictMono r) (h₀ : ∀ i, 1 ≤ r i)
    (hP : ∀ i, r i ≤ P) (he : ∀ i, e i ≤ 1)
    (hx : ∀ x ∈ exterior, 2 * b + 2 * P + 1 < x) (i : Fin R) (d : ℕ) (hd : d ≤ e i) :
    splitSymplecticContent (residualSites b P r e exterior) (2 * b + 2 * r i + d) =
      ((lineWeight r e i : ℝ) + 1) / 2 := by
  have h := splitSymplectic_plateau_pair_contents (tailSites b + tailSites b) exterior
    (tails_card b) (tails_bound b) hx r e hr h₀ hP he i d hd
  have hi := (position_bounds r hr h₀ hP).2 i
  simpa only [residualSites, lineWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub hi.1, Nat.cast_one] using h.trans (by ring)

theorem residual_unmatched_content {P R : ℕ} (b : ℕ) (r e : Fin R → ℕ)
    (exterior : Multiset ℕ) (hr : StrictMono r) (h₀ : ∀ i, 1 ≤ r i) (he : ∀ i, e i ≤ 1)
    (hx : ∀ x ∈ exterior, 2 * b + 2 * P + 1 < x)
    (u : ℕ) (hu : 1 ≤ u) (hP : u ≤ P) (hun : ∀ i, r i ≠ u) :
    splitSymplecticContent (residualSites b P r e exterior) (2 * b + 2 * u) =
      (u : ℝ) - ((Finset.univ.filter fun i ↦ r i < u).card : ℝ) :=
  splitSymplectic_plateau_unmatched_content (tailSites b + tailSites b) exterior
    (tails_card b) (tails_bound b) hx r e hr h₀ he u hu hP hun

/-- The unmatched residual contents, in increasing order, are `1,…,m`. -/
theorem residual_unmatched_enumeration {P R : ℕ} (b : ℕ) (r e : Fin R → ℕ)
    (exterior : Multiset ℕ) (hr : StrictMono r) (h₀ : ∀ i, 1 ≤ r i)
    (hP : ∀ i, r i ≤ P) (he : ∀ i, e i ≤ 1)
    (hx : ∀ x ∈ exterior, 2 * b + 2 * P + 1 < x) :
    ∃ E : Fin (P - R) ≃o ↥(Finset.Icc 1 P \ Finset.univ.image r),
      ∀ j, splitSymplecticContent (residualSites b P r e exterior) (2 * b + 2 * (E j).val) =
        (j.val : ℝ) + 1 := by
  let T := Finset.univ.image r
  have hT : T ⊆ Finset.Icc 1 P := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_Icc.mpr ⟨h₀ i, hP i⟩
  have hcard : T.card = R := by simp [T, Finset.card_image_of_injective _ hr.injective]
  have henum := splitSymplectic_plateau_unmatched_enumeration P T hT
  rw [hcard] at henum
  obtain ⟨E, hE⟩ := henum
  refine ⟨E, fun j ↦ ?_⟩
  have hu := Finset.mem_sdiff.mp (E j).property
  obtain ⟨hu₀, huP⟩ := Finset.mem_Icc.mp hu.1
  have hun (i) : r i ≠ (E j).val := fun hi ↦ hu.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  rw [residual_unmatched_content b r e exterior hr h₀ he hx _ hu₀ huP hun]
  have hc : (T.filter (· < (E j).val)).card =
      (Finset.univ.filter fun i ↦ r i < (E j).val).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hr.injective]
  have hj := hE j
  rw [hc] at hj
  have hn : (Finset.univ.filter fun i ↦ r i < (E j).val).card ≤ (E j).val := by omega
  exact_mod_cast (show (E j).val - (Finset.univ.filter fun i ↦ r i < (E j).val).card =
    j.val + 1 from hj)

/-- The retained pairs and the unmatched string are strictly below the
first exterior content, including the exceptional site `2a+2`. -/
theorem residual_exterior_gap {P R B : ℕ} (b : ℕ) (r e : Fin R → ℕ)
    (exterior : Multiset ℕ) (hr : StrictMono r) (h₀ : ∀ i, 1 ≤ r i)
    (hP : ∀ i, r i ≤ P) (he : ∀ i, e i ≤ 1)
    (hx : ∀ x ∈ exterior, B ≤ x) (hB : 2 * b + 2 * P + 2 ≤ B)
    (htie : exterior.count B ≤ 2)
    (hnear : B = 2 * b + 2 * P + 2 → exterior.count B = 1 ∧
      ∀ i, 2 * b + 2 * r i + e i + 2 * (R - i.val) ≤ B) :
    (∀ i, ((lineWeight r e i : ℝ) + 1) / 2 <
      splitSymplecticContent (residualSites b P r e exterior) B) ∧
      (P : ℝ) - R < splitSymplecticContent (residualSites b P r e exterior) B := by
  have h := splitSymplectic_plateau_first_exterior_gap (tailSites b + tailSites b) exterior
    (tails_card b) (tails_bound b) hx hB r e hr hP he htie hnear
  refine ⟨fun i ↦ ?_, h.2⟩
  have hi := (position_bounds r hr h₀ hP).2 i
  have h' : (r i : ℝ) - (i.val + 1) + (1 + e i) / 2 <
      splitSymplecticContent (residualSites b P r e exterior) B := h.1 i
  convert h' using 1
  simp only [lineWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub hi.1, Nat.cast_one]
  ring

end ClassicalFPP.SectionFive
