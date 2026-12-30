import ClassicalFPP.SectionFourPlateauSites

/-! Maximal plateaux and the selected negative exterior sites in Lemma 4.6. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

def positiveIndex {n : ℕ} (μ : Fin n → ℤ) (j : Fin (positiveIndices μ).card) : Fin n :=
  ⟨j.val, by have := exterior_counts_le μ; have := j.isLt; omega⟩

theorem positive_weight_lower_bound {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (j : Fin (positiveIndices μ).card) :
    ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 1 ≤ μ (positiveIndex μ j) := by
  have hj := j.isLt
  have hPQ := exterior_counts_le μ
  let i : Fin n := ⟨(positiveIndices μ).card - 1, by omega⟩
  have hw := upper_exterior_weight_bound μ hμ i (by dsimp only [i]; omega)
  exact hw.trans (hμ (by change j.val ≤ (positiveIndices μ).card - 1; omega))

/-- The maximal plateau required in the manuscript exists for every
dominant integral compact weight. -/
theorem exists_upperPlateau {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ∃ p, IsUpperPlateau μ p := by
  let P := (positiveIndices μ).card
  let Q := (negativeIndices μ).card
  let f : Fin P → ℤ := fun i ↦ μ (positiveIndex μ i)
  have hf : Antitone f := fun i j hij ↦ hμ (by exact hij)
  let a := (Finset.univ.filter fun i : Fin P ↦ (P : ℤ) - Q + 1 < f i).card
  have ha : a ≤ P := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (fun i : Fin P ↦ (P : ℤ) - Q + 1 < f i) Finset.univ)
  refine ⟨P - a, ?_, ?_, ?_⟩
  · change P - a ≤ P; omega
  · intro i hi hip
    let j : Fin P := ⟨i.val, hip⟩
    have h := upperLevel_card_iff f hf ((P : ℤ) - Q + 1) j
    have hl := positive_weight_lower_bound μ hμ j
    have he : positiveIndex μ j = i := Fin.ext rfl
    rw [he] at hl
    change ((P : ℤ) - Q + 1 < μ (positiveIndex μ j) ↔ i.val < a) at h
    rw [he] at h
    change P - (P - a) ≤ i.val at hi
    change μ i = (P : ℤ) - Q + 1
    omega
  · intro i hi
    have hip : i.val < P := by change i.val < P - (P - a) at hi; omega
    let j : Fin P := ⟨i.val, hip⟩
    have h := upperLevel_card_iff f hf ((P : ℤ) - Q + 1) j
    have he : positiveIndex μ j = i := Fin.ext rfl
    have hj : j.val < a := by change i.val < P - (P - a) at hi; dsimp only [j]; omega
    have hw := h.mpr hj
    change (P : ℤ) - Q + 1 < μ (positiveIndex μ j) at hw
    rw [he] at hw
    change (P : ℤ) - Q + 2 ≤ μ i
    omega

def negativeSite {n : ℕ} (μ : Fin n → ℤ) (i : Fin (negativeIndices μ).card) : ℕ :=
  (site μ (negativeIndex μ i)).natAbs

theorem negativeSite_monotone {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    Monotone (negativeSite μ) := by
  intro i j hij
  have h := negative_sites_spacing μ hμ i j hij
  change negativeSite μ i + 2 * (j.val - i.val) ≤ negativeSite μ j at h
  omega

theorem negativeSite_strictMono {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    StrictMono (negativeSite μ) := by
  intro i j hij
  have h := negative_sites_spacing μ hμ i j hij.le
  have hij' : i.val < j.val := hij
  change negativeSite μ i + 2 * (j.val - i.val) ≤ negativeSite μ j at h
  omega

theorem monotone_prefix_card_iff {n : ℕ} (X : Fin n → ℕ) (hX : Monotone X)
    (T : ℕ) (i : Fin n) :
    X i ≤ T ↔ i.val < (Finset.univ.filter (fun j ↦ X j ≤ T)).card := by
  have hf : Antitone (show Fin n → OrderDual ℕ from X) := hX
  have h := upperLevel_card_iff (show Fin n → OrderDual ℕ from X) hf
    (show OrderDual ℕ from (T + 1 : ℕ)) i
  change (X i < T + 1 ↔ i.val < (Finset.univ.filter (fun j ↦ X j < T + 1)).card) at h
  simpa only [Nat.lt_succ_iff] using h

/-- The number of negative exterior sites retained at the plateau cut. -/
def retainedNegativeCount {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : ℕ :=
  (Finset.univ.filter fun i ↦ negativeSite μ i ≤ centralRank μ + 2 * p + 1).card

theorem retainedNegativeCount_le {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) :
    retainedNegativeCount μ p ≤ (negativeIndices μ).card := by
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

def retainedNegativeIndex {n : ℕ} (μ : Fin n → ℤ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) : Fin (negativeIndices μ).card :=
  ⟨i.val, i.isLt.trans_le (retainedNegativeCount_le μ p)⟩

def retainedNegativeSite {n : ℕ} (μ : Fin n → ℤ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) : ℕ := negativeSite μ (retainedNegativeIndex μ p i)

theorem retainedNegativeSite_bounds {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) :
    centralRank μ + 2 ≤ retainedNegativeSite μ p i ∧
      retainedNegativeSite μ p i ≤ centralRank μ + 2 * p + 1 := by
  have hl := negative_site_lower_bound μ hμ (retainedNegativeIndex μ p i)
  have hu := (monotone_prefix_card_iff (negativeSite μ) (negativeSite_monotone μ hμ)
    (centralRank μ + 2 * p + 1) (retainedNegativeIndex μ p i)).mpr i.isLt
  constructor
  · change centralRank μ + 2 ≤ negativeSite μ (retainedNegativeIndex μ p i)
    change centralRank μ + 2 + 2 * i.val ≤ negativeSite μ (retainedNegativeIndex μ p i) at hl
    omega
  · exact hu

def pairPosition {n : ℕ} (μ : Fin n → ℤ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) : ℕ := (retainedNegativeSite μ p i - centralRank μ) / 2

def pairParity {n : ℕ} (μ : Fin n → ℤ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) : ℕ := (retainedNegativeSite μ p i - centralRank μ) % 2

theorem pairPosition_bounds {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) :
    1 ≤ pairPosition μ p i ∧ pairPosition μ p i ≤ p ∧ pairParity μ p i ≤ 1 ∧
      retainedNegativeSite μ p i = centralRank μ + 2 * pairPosition μ p i + pairParity μ p i := by
  obtain ⟨hl, hu⟩ := retainedNegativeSite_bounds μ hμ p i
  dsimp only [pairPosition, pairParity]
  omega

theorem pairPosition_strictMono {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (p : ℕ) :
    StrictMono (pairPosition μ p) := by
  intro i j hij
  have h := negative_sites_spacing μ hμ (retainedNegativeIndex μ p i)
    (retainedNegativeIndex μ p j) hij.le
  have hi := (retainedNegativeSite_bounds μ hμ p i).1
  have hj := (retainedNegativeSite_bounds μ hμ p j).1
  have hij' : i.val < j.val := hij
  change retainedNegativeSite μ p i + 2 * (j.val - i.val) ≤ retainedNegativeSite μ p j at h
  dsimp only [pairPosition]
  omega

theorem retainedNegativeCount_le_plateau {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (p : ℕ) :
    retainedNegativeCount μ p ≤ p := by
  let f : Fin (retainedNegativeCount μ p) → Fin p := fun i ↦
    ⟨pairPosition μ p i - 1, by have := pairPosition_bounds μ hμ p i; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply (pairPosition_strictMono μ hμ p).injective
    have h := congrArg Fin.val hij
    have hi := (pairPosition_bounds μ hμ p i).1
    have hj := (pairPosition_bounds μ hμ p j).1
    dsimp only [f] at h
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- A negative site excluded immediately after the cut has the spacing
needed at the exceptional endpoint of the plateau argument. -/
theorem first_excluded_negative_spacing {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (p : ℕ) (hq : retainedNegativeCount μ p < (negativeIndices μ).card) :
    let j : Fin (negativeIndices μ).card := ⟨retainedNegativeCount μ p, hq⟩
    centralRank μ + 2 * p + 2 ≤ negativeSite μ j ∧
      ∀ i : Fin (retainedNegativeCount μ p),
        retainedNegativeSite μ p i + 2 * (retainedNegativeCount μ p - i.val) ≤ negativeSite μ j := by
  intro j
  have h := monotone_prefix_card_iff (negativeSite μ) (negativeSite_monotone μ hμ)
    (centralRank μ + 2 * p + 1) j
  constructor
  · have hn : ¬ negativeSite μ j ≤ centralRank μ + 2 * p + 1 := by
      intro ht
      have hh := h.mp ht
      change retainedNegativeCount μ p < retainedNegativeCount μ p at hh
      exact lt_irrefl _ hh
    omega
  · intro i
    exact negative_sites_spacing μ hμ (retainedNegativeIndex μ p i) j (by exact i.isLt.le)

end ClassicalFPP.SectionFour
