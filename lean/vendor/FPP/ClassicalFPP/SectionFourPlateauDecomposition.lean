import ClassicalFPP.SectionFourPlateauSelection

/-! The decomposition of the actual absolute-site multiset in Lemma 4.6. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

theorem segmentMultiset_prefix_split {α : Type*} {n : ℕ} (f : Fin n → α)
    (a : ℕ) (ha : a ≤ n) :
    Finset.univ.val.map f = segmentMultiset f 0 a (by omega) +
      segmentMultiset f a (n - a) (by omega) := by
  have hlen : n = a + (n - a) := by omega
  calc
    _ = segmentMultiset f 0 n (by omega) := (segmentMultiset_all f).symm
    _ = segmentMultiset f 0 (a + (n - a)) (by omega) := by congr 1
    _ = _ := by simpa only [Nat.zero_add] using segmentMultiset_split f 0 a (n - a) (by omega)

theorem segmentMultiset_four {α : Type*} {n : ℕ} (f : Fin n → α)
    (a b c d : ℕ) (h : a + b + c + d = n) :
    Finset.univ.val.map f = segmentMultiset f 0 a (by omega) +
      segmentMultiset f a b (by omega) + segmentMultiset f (a + b) c (by omega) +
        segmentMultiset f (a + b + c) d (by omega) := by
  have hlen : n = a + (b + (c + d)) := by omega
  calc
    _ = segmentMultiset f 0 n (by omega) := (segmentMultiset_all f).symm
    _ = segmentMultiset f 0 (a + (b + (c + d))) (by omega) := by congr 1
    _ = _ := by
      rw [segmentMultiset_split f 0 a (b + (c + d)) (by omega)]
      simp only [Nat.zero_add]
      rw [segmentMultiset_split f a b (c + d) (by omega),
        segmentMultiset_split f (a + b) c d (by omega)]
      simp only [add_assoc]

theorem centralIndices_iff_interval {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (i : Fin n) :
    i ∈ centralIndices μ ↔ (positiveIndices μ).card ≤ i.val ∧ i.val < n - (negativeIndices μ).card := by
  have hP := upperLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ) (1 / 2) i
  have hQ := lowerLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ) (-1 / 2) i
  change (1 / 2 < signedContent μ i ↔ i.val < (positiveIndices μ).card) at hP
  change (signedContent μ i < -1 / 2 ↔ n - (negativeIndices μ).card ≤ i.val) at hQ
  simp only [centralIndices, Finset.mem_filter, Finset.mem_univ, true_and, abs_le]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · exact le_of_not_gt fun h ↦ (not_lt_of_ge hu) (hP.mpr h)
    · apply lt_of_not_ge
      intro h
      have hn := hQ.mpr h
      linarith
  · rintro ⟨hi, hj⟩
    constructor
    · by_contra hn
      have h : signedContent μ i < -1 / 2 := by linarith
      exact (not_le_of_gt hj) (hQ.mp h)
    · exact le_of_not_gt fun h ↦ (not_lt_of_ge hi) (hP.mp h)

theorem centralSites_eq_segment {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    centralSites μ = segmentMultiset (fun i ↦ (site μ i).natAbs)
      (positiveIndices μ).card (centralRank μ) (by have := exterior_counts_le μ; dsimp [centralRank]; omega) := by
  let e : Fin (centralRank μ) ↪ Fin n :=
    ⟨centralIndex μ, fun i j h ↦ Fin.ext (by
      have hh := congrArg Fin.val h
      dsimp only [centralIndex] at hh
      omega)⟩
  have hset : centralIndices μ = Finset.univ.map e := by
    ext i
    constructor
    · intro hi
      obtain ⟨hl, hu⟩ := (centralIndices_iff_interval μ hμ i).mp hi
      let j : Fin (centralRank μ) := ⟨i.val - (positiveIndices μ).card, by
        dsimp only [centralRank]; omega⟩
      refine Finset.mem_map.mpr ⟨j, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change (positiveIndices μ).card + (i.val - (positiveIndices μ).card) = i.val
      omega
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact centralIndex_mem μ hμ j
  unfold centralSites
  rw [hset]
  change (Finset.univ.val.map e).map (fun i ↦ (site μ i).natAbs) = _
  rw [Multiset.map_map]
  rfl

def plateauPositiveSites {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : Multiset ℕ :=
  Finset.univ.val.map (fun j : Fin p ↦ centralRank μ + 2 * (j.val + 1))

def plateauNegativeSites {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : Multiset ℕ :=
  Finset.univ.val.map (retainedNegativeSite μ p)

def positiveExteriorSites {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : Multiset ℕ :=
  segmentMultiset (fun i ↦ (site μ i).natAbs) 0 ((positiveIndices μ).card - p)
    (by have := exterior_counts_le μ; omega)

def excludedNegativeSites {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : Multiset ℕ :=
  segmentMultiset (negativeSite μ) (retainedNegativeCount μ p)
    ((negativeIndices μ).card - retainedNegativeCount μ p) (by have := retainedNegativeCount_le μ p; omega)

def plateauExteriorSites {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : Multiset ℕ :=
  positiveExteriorSites μ p + excludedNegativeSites μ p

theorem plateauPositiveSites_eq_segment {n : ℕ} (μ : Fin n → ℤ) {p : ℕ}
    (hp : IsUpperPlateau μ p) :
    segmentMultiset (fun i ↦ (site μ i).natAbs) ((positiveIndices μ).card - p) p
      (by have := exterior_counts_le μ; have := hp.1; omega) = plateauPositiveSites μ p := by
  let f : Fin p → ℕ := fun j ↦ centralRank μ + 2 * (j.val + 1)
  have he : (fun j : Fin p ↦
      (site μ ⟨(positiveIndices μ).card - p + j.val, by
        have := hp.1; have := exterior_counts_le μ; have := j.isLt; omega⟩).natAbs) = f ∘ Fin.revPerm := by
    funext j
    have h := plateau_absSite_value μ hp j.rev
    have hi : plateauIndex μ hp.1 j.rev =
        ⟨(positiveIndices μ).card - p + j.val, by
          have := hp.1; have := exterior_counts_le μ; have := j.isLt; omega⟩ := by
      apply Fin.ext
      have := hp.1
      have := j.isLt
      simp only [plateauIndex, Fin.val_rev]
      omega
    simpa only [hi, Function.comp_apply, Fin.revPerm_apply, f] using h
  unfold segmentMultiset
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  rfl

/-- The original absolute-site multiset is the sum of the central sites,
the plateau, its retained negative partners, and the two excluded tails. -/
theorem absoluteSites_plateau_decomposition {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) :
    absoluteSites μ = centralSites μ + plateauPositiveSites μ p + plateauNegativeSites μ p +
      plateauExteriorSites μ p := by
  let P := (positiveIndices μ).card
  let Q := (negativeIndices μ).card
  let c := centralRank μ
  let a := P - p
  have hPQ := exterior_counts_le μ
  have hp₀ := hp.1
  have hlen : a + p + c + Q = n := by dsimp only [a, P, Q, c, centralRank]; omega
  have hAP : a + p = P := by dsimp only [a]; omega
  have hPC : P + c = n - Q := by dsimp only [P, Q, c, centralRank]; omega
  have hdecomp := segmentMultiset_four (fun i ↦ (site μ i).natAbs) a p c Q hlen
  simp only [hAP] at hdecomp
  have hcenter := centralSites_eq_segment μ hμ
  have hpositive := plateauPositiveSites_eq_segment μ hp
  have hnegative : segmentMultiset (fun i ↦ (site μ i).natAbs) (P + c) Q (by omega) =
      Finset.univ.val.map (negativeSite μ) := by
    simp only [hPC, segmentMultiset, negativeSite, negativeIndex]
    rfl
  rw [← hcenter, hnegative, hpositive] at hdecomp
  have htail := segmentMultiset_prefix_split (negativeSite μ)
    (retainedNegativeCount μ p) (retainedNegativeCount_le μ p)
  have hfirst : segmentMultiset (negativeSite μ) 0 (retainedNegativeCount μ p) (by
      have := retainedNegativeCount_le μ p; omega) = plateauNegativeSites μ p := by
    unfold segmentMultiset plateauNegativeSites retainedNegativeSite retainedNegativeIndex
    simp only [Nat.zero_add]
  rw [hfirst] at htail
  rw [htail] at hdecomp
  change absoluteSites μ = _ at hdecomp
  unfold plateauExteriorSites positiveExteriorSites excludedNegativeSites
  rw [hdecomp]
  dsimp only [a, P]
  ac_rfl

end ClassicalFPP.SectionFour
