import ClassicalFPP.SectionFourCentralCut
import ClassicalFPP.SplitSymplecticPlateau
import Mathlib.Data.List.OfFn

/-! The actual shifted sites retained by the plateau in Lemma 4.6. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

/-- The multiset of values on a consecutive interval of a finite sequence. -/
def segmentMultiset {α : Type*} {n : ℕ} (f : Fin n → α) (a b : ℕ)
    (h : a + b ≤ n) : Multiset α :=
  Finset.univ.val.map (fun i : Fin b ↦ f ⟨a + i.val, by have := i.isLt; omega⟩)

theorem segmentMultiset_split {α : Type*} {n : ℕ} (f : Fin n → α)
    (a b c : ℕ) (h : a + (b + c) ≤ n) :
    segmentMultiset f a (b + c) h =
      segmentMultiset f a b (by omega) + segmentMultiset f (a + b) c (by omega) := by
  simp only [segmentMultiset, Fin.univ_val_map]
  rw [List.ofFn_add]
  simp only [Fin.val_natAdd, Nat.add_assoc]
  rfl

theorem segmentMultiset_all {α : Type*} {n : ℕ} (f : Fin n → α) :
    segmentMultiset f 0 n (by omega) = Finset.univ.val.map f := by
  apply congrArg (Multiset.map · Finset.univ.val)
  funext i
  congr 1
  exact Fin.ext (Nat.zero_add i.val)

/-- Every site of the original central interval has absolute value at
most its cardinality. -/
theorem centralSites_bound {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {b : ℕ} (hb : b ∈ centralSites μ) : b ≤ centralRank μ := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hb
  have hic := (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2
  have hsep (d : ℕ) (hd : d ∈ exteriorSites μ) : (site μ i).natAbs < d := by
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hd
    exact central_site_lt_exterior μ hμ i j hic
      (lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2)
  have h := splitSymplecticCentralSite_le_card (centralSites μ) (exteriorSites μ)
    (Multiset.mem_map.mpr ⟨i, hi, rfl⟩) hsep (by
      rw [centralSites_add_exteriorSites, ← abs_signedContent]
      exact hic)
  simpa only [centralSites_card, centralRank] using h

/-- A maximal upper plateau in the original dominant compact weight.
The last condition also describes the empty plateau. -/
def IsUpperPlateau {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : Prop :=
  p ≤ (positiveIndices μ).card ∧
    (∀ i : Fin n, (positiveIndices μ).card - p ≤ i.val → i.val < (positiveIndices μ).card →
      μ i = ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 1) ∧
    ∀ i : Fin n, i.val < (positiveIndices μ).card - p →
      ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 2 ≤ μ i

/-- The position corresponding to the `j+1`st plateau site counted
outwards from the original central interval. -/
def plateauIndex {n : ℕ} (μ : Fin n → ℤ) {p : ℕ}
    (hp : p ≤ (positiveIndices μ).card) (j : Fin p) : Fin n :=
  ⟨(positiveIndices μ).card - (j.val + 1), by
    have h := exterior_counts_le μ
    have hj := j.isLt
    omega⟩

/-- The negative exterior positions are in increasing order of absolute site. -/
def negativeIndex {n : ℕ} (μ : Fin n → ℤ) (j : Fin (negativeIndices μ).card) : Fin n :=
  ⟨n - (negativeIndices μ).card + j.val, by
    have h := exterior_counts_le μ
    have hj := j.isLt
    omega⟩

theorem negativeIndex_site_neg {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (j : Fin (negativeIndices μ).card) : site μ (negativeIndex μ j) < 0 := by
  have hcut := lowerLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ)
    (-1 / 2) (negativeIndex μ j)
  have hn : signedContent μ (negativeIndex μ j) < -1 / 2 := hcut.mpr (by
    change n - (negativeIndices μ).card ≤ n - (negativeIndices μ).card + j.val
    omega)
  by_contra hy
  rw [signedContent_of_nonneg μ _ (le_of_not_gt hy)] at hn
  have hg : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ (negativeIndex μ j)).natAbs :=
    le_max_left _ _
  linarith

theorem plateau_site_value {n : ℕ} (μ : Fin n → ℤ) {p : ℕ}
    (hp : IsUpperPlateau μ p) (j : Fin p) :
    site μ (plateauIndex μ hp.1 j) = (centralRank μ : ℤ) + 2 * (j.val + 1) := by
  have hj := j.isLt
  have hp₀ := hp.1
  have hPQ := exterior_counts_le μ
  have hw := hp.2.1 (plateauIndex μ hp.1 j) (by dsimp only [plateauIndex]; omega)
    (by dsimp only [plateauIndex]; omega)
  change μ (plateauIndex μ hp.1 j) + (n : ℤ) - 1 - 2 *
    (plateauIndex μ hp.1 j).val = _
  rw [hw]
  dsimp only [centralRank, plateauIndex]
  omega

theorem plateau_absSite_value {n : ℕ} (μ : Fin n → ℤ) {p : ℕ}
    (hp : IsUpperPlateau μ p) (j : Fin p) :
    (site μ (plateauIndex μ hp.1 j)).natAbs = centralRank μ + 2 * (j.val + 1) := by
  rw [plateau_site_value μ hp]
  exact_mod_cast Int.natAbs_natCast (centralRank μ + 2 * (j.val + 1))

theorem negative_site_lower_bound {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (j : Fin (negativeIndices μ).card) :
    centralRank μ + 2 + 2 * j.val ≤ (site μ (negativeIndex μ j)).natAbs := by
  have hPQ := exterior_counts_le μ
  have hj := j.isLt
  let i : Fin n := ⟨n - (negativeIndices μ).card, by omega⟩
  have hw := lower_exterior_weight_bound μ hμ i rfl
  have hm : μ (negativeIndex μ j) ≤ μ i := hμ (by
    change n - (negativeIndices μ).card ≤ n - (negativeIndices μ).card + j.val
    omega)
  have hy := Int.natCast_natAbs (site μ (negativeIndex μ j))
  rw [abs_of_neg (negativeIndex_site_neg μ hμ j)] at hy
  have he : ((site μ (negativeIndex μ j)).natAbs : ℤ) =
      -μ (negativeIndex μ j) - (n : ℤ) + 1 + 2 * (n - (negativeIndices μ).card + j.val : ℕ) := by
    rw [hy]
    simp only [site, negativeIndex]
    ring
  dsimp only [centralRank]
  omega

theorem negative_sites_spacing {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin (negativeIndices μ).card) (hij : i ≤ j) :
    (site μ (negativeIndex μ i)).natAbs + 2 * (j.val - i.val) ≤
      (site μ (negativeIndex μ j)).natAbs := by
  have hm : μ (negativeIndex μ j) ≤ μ (negativeIndex μ i) := hμ (by
    change n - (negativeIndices μ).card + i.val ≤ n - (negativeIndices μ).card + j.val
    omega)
  have hi := Int.natCast_natAbs (site μ (negativeIndex μ i))
  have hj := Int.natCast_natAbs (site μ (negativeIndex μ j))
  rw [abs_of_neg (negativeIndex_site_neg μ hμ i)] at hi
  rw [abs_of_neg (negativeIndex_site_neg μ hμ j)] at hj
  have he : site μ (negativeIndex μ i) - site μ (negativeIndex μ j) =
      μ (negativeIndex μ i) - μ (negativeIndex μ j) + 2 * (j.val - i.val : ℕ) := by
    simp only [site, negativeIndex, Nat.cast_add, Nat.cast_sub hij]
    ring
  omega

theorem positive_exterior_site_bound {n : ℕ} (μ : Fin n → ℤ) {p : ℕ}
    (hp : IsUpperPlateau μ p) (i : Fin n) (hi : i.val < (positiveIndices μ).card - p) :
    (centralRank μ : ℤ) + 2 * p + 3 ≤ site μ i := by
  have hw := hp.2.2 i hi
  have hPQ := exterior_counts_le μ
  dsimp only [site, centralRank]
  omega

end ClassicalFPP.SectionFour
