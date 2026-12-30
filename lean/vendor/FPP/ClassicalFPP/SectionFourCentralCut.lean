import ClassicalFPP.SectionFourCentral

/-! The central interval and its exterior boundary in Lemma 4.4. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

def positiveIndices {n : ℕ} (μ : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ 1 / 2 < signedContent μ i)

def negativeIndices {n : ℕ} (μ : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ signedContent μ i < -1 / 2)

def centralIndices {n : ℕ} (μ : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ |signedContent μ i| ≤ 1 / 2)

def centralSites {n : ℕ} (μ : Fin n → ℤ) : Multiset ℕ :=
  (centralIndices μ).val.map (fun i ↦ (site μ i).natAbs)

def exteriorSites {n : ℕ} (μ : Fin n → ℤ) : Multiset ℕ :=
  (Finset.univ.filter (fun i ↦ ¬ |signedContent μ i| ≤ 1 / 2)).val.map
    (fun i ↦ (site μ i).natAbs)

theorem positive_negative_disjoint {n : ℕ} (μ : Fin n → ℤ) :
    Disjoint (positiveIndices μ) (negativeIndices μ) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have h₁ := (Finset.mem_filter.mp hi).2
  have h₂ := (Finset.mem_filter.mp hj).2
  linarith

theorem exterior_counts_le {n : ℕ} (μ : Fin n → ℤ) :
    (positiveIndices μ).card + (negativeIndices μ).card ≤ n := by
  rw [← Finset.card_union_of_disjoint (positive_negative_disjoint μ)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem centralSites_card {n : ℕ} (μ : Fin n → ℤ) :
    (centralSites μ).card = n - (positiveIndices μ).card - (negativeIndices μ).card := by
  have he : centralIndices μ = Finset.univ \ (positiveIndices μ ∪ negativeIndices μ) := by
    ext i
    simp only [centralIndices, positiveIndices, negativeIndices, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union, not_or]
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [centralSites, Multiset.card_map, ← Finset.card_def, he,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint (positive_negative_disjoint μ), Finset.card_univ,
    Fintype.card_fin, Nat.sub_add_eq]

theorem centralSites_add_exteriorSites {n : ℕ} (μ : Fin n → ℤ) :
    centralSites μ + exteriorSites μ = absoluteSites μ := by
  change ((Finset.univ.val.filter (fun i ↦ |signedContent μ i| ≤ 1 / 2)).map
      (fun i ↦ (site μ i).natAbs)) +
    ((Finset.univ.val.filter (fun i ↦ ¬ |signedContent μ i| ≤ 1 / 2)).map
      (fun i ↦ (site μ i).natAbs)) = _
  rw [← Multiset.map_add, Multiset.filter_add_not]
  rfl

theorem lowerLevel_card_iff {α : Type*} [LinearOrder α] {n : ℕ}
    (f : Fin n → α) (hf : Antitone f) (a : α) (i : Fin n) :
    f i < a ↔ n - (Finset.univ.filter (fun j ↦ f j < a)).card ≤ i.val := by
  classical
  constructor
  · intro hi
    have hsub : Finset.Ici i ⊆ Finset.univ.filter (fun j ↦ f j < a) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf (Finset.mem_Ici.mp hj)).trans_lt hi⟩
    have h := Finset.card_le_card hsub
    rw [Fin.card_Ici] at h
    omega
  · intro hi
    by_contra hn
    have hsub : Finset.univ.filter (fun j ↦ f j < a) ⊆ Finset.Ioi i := by
      intro j hj
      apply Finset.mem_Ioi.mpr
      by_contra hji
      have h := hf (le_of_not_gt hji)
      exact (not_lt_of_ge ((le_of_not_gt hn).trans h)) (Finset.mem_filter.mp hj).2
    have h := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at h
    have hin := i.isLt
    omega

def centralRank {n : ℕ} (μ : Fin n → ℤ) : ℕ :=
  n - (positiveIndices μ).card - (negativeIndices μ).card

def centralIndex {n : ℕ} (μ : Fin n → ℤ) (i : Fin (centralRank μ)) : Fin n :=
  ⟨(positiveIndices μ).card + i.val, by
    have hi := i.isLt
    have h := exterior_counts_le μ
    dsimp only [centralRank] at hi
    omega⟩

def centralWeight {n : ℕ} (μ : Fin n → ℤ) (i : Fin (centralRank μ)) : ℤ :=
  μ (centralIndex μ i) - ((positiveIndices μ).card - (negativeIndices μ).card : ℤ)

theorem centralWeight_antitone {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    Antitone (centralWeight μ) := by
  intro i j hij
  apply sub_le_sub_right
  apply hμ
  change (positiveIndices μ).card + i.val ≤ (positiveIndices μ).card + j.val
  exact Nat.add_le_add_left hij _

theorem central_site_eq {n : ℕ} (μ : Fin n → ℤ) (i : Fin (centralRank μ)) :
    site (centralWeight μ) i = site μ (centralIndex μ i) := by
  have h := exterior_counts_le μ
  dsimp only [site, centralWeight, centralIndex, centralRank]
  omega

theorem centralIndex_mem {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin (centralRank μ)) : centralIndex μ i ∈ centralIndices μ := by
  have hP := upperLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ)
    (1 / 2) (centralIndex μ i)
  have hQ := lowerLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ)
    (-1 / 2) (centralIndex μ i)
  have hi := i.isLt
  change (1 / 2 < signedContent μ (centralIndex μ i) ↔
    (positiveIndices μ).card + i.val < (positiveIndices μ).card) at hP
  change (signedContent μ (centralIndex μ i) < -1 / 2 ↔
    n - (negativeIndices μ).card ≤ (positiveIndices μ).card + i.val) at hQ
  have hp : signedContent μ (centralIndex μ i) ≤ 1 / 2 := by
    by_contra hn
    have h := hP.mp (lt_of_not_ge hn)
    omega
  have hq : -1 / 2 ≤ signedContent μ (centralIndex μ i) := by
    by_contra hn
    have h := hQ.mp (lt_of_not_ge hn)
    dsimp only [centralRank] at hi
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, abs_le.mpr ⟨by linarith, hp⟩⟩

/-- The central compact weight determined by the actual content cut has
every entry in `{-1,0,1}`. -/
theorem centralWeight_bounds_from_contents {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ∀ i, -1 ≤ centralWeight μ i ∧ centralWeight μ i ≤ 1 := by
  have hm := centralWeight_antitone μ hμ
  have hc : (centralSites μ).card = centralRank μ := centralSites_card μ
  have hy (i : Fin (centralRank μ)) : (site (centralWeight μ) i).natAbs ∈ centralSites μ := by
    rw [central_site_eq]
    exact Multiset.mem_map.mpr ⟨centralIndex μ i, Finset.mem_val.mpr (centralIndex_mem μ hμ i), rfl⟩
  have hs (i : Fin (centralRank μ)) (d : ℕ) (hd : d ∈ exteriorSites μ) :
      (site (centralWeight μ) i).natAbs < d := by
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hd
    rw [central_site_eq]
    exact central_site_lt_exterior μ hμ _ j
      (Finset.mem_filter.mp (centralIndex_mem μ hμ i)).2
      (lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2)
  have hb (i : Fin (centralRank μ)) :
      splitSymplecticContent (centralSites μ + exteriorSites μ)
        (site (centralWeight μ) i).natAbs ≤ 1 / 2 := by
    rw [centralSites_add_exteriorSites, central_site_eq,
      ← abs_signedContent]
    exact (Finset.mem_filter.mp (centralIndex_mem μ hμ i)).2
  exact central_weight_bounds_all _ hm _ _ hc hy hs hb

/-- The compact normal form of Lemma 4.4 for the original content cut,
including the empty central interval. -/
theorem central_normal_form_of_contents {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ∃ s j b : ℕ, 2 * s + j + b = centralRank μ ∧
      ((∀ i, centralWeight μ i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) ∨
        ∀ i, dualWeight (centralWeight μ) i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :=
  central_weight_normal_form _ (centralWeight_antitone μ hμ) (centralWeight_bounds_from_contents μ hμ)

/-- The upper exterior inequality in Lemma 4.4. -/
theorem upper_exterior_weight_bound {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin n) (hi : i.val + 1 = (positiveIndices μ).card) :
    ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 1 ≤ μ i := by
  have hcut := upperLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ) (1 / 2) i
  have hpos : 1 / 2 < signedContent μ i := hcut.mpr (by change i.val < (positiveIndices μ).card; omega)
  have hy : 0 < site μ i := by
    by_contra hn
    rw [signedContent_of_nonpos μ i (le_of_not_gt hn)] at hpos
    have hg : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := le_max_left _ _
    linarith
  by_contra hn
  have hw : μ i ≤ ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card := by omega
  have hcard := centralSites_card μ
  have hPQ := exterior_counts_le μ
  have habs := Int.natCast_natAbs (site μ i)
  rw [abs_of_pos hy] at habs
  have hb : (site μ i).natAbs ≤ (centralSites μ).card + 1 := by
    rw [hcard]
    have hv : site μ i ≤ ((n - (positiveIndices μ).card - (negativeIndices μ).card : ℕ) : ℤ) + 1 := by
      change μ i + (n : ℤ) - 1 - 2 * i.val ≤ _
      omega
    rw [← habs] at hv
    exact_mod_cast hv
  have hsep (d : ℕ) (hd : d ∈ centralSites μ) : d < (site μ i).natAbs := by
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hd
    apply central_site_lt_exterior μ hμ j i
      (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
    rw [abs_of_pos (by linarith : 0 < signedContent μ i)]
    exact hpos
  have hz := splitSymplecticExteriorSite_content_eq_zero (centralSites μ) (exteriorSites μ) hsep hb
  rw [centralSites_add_exteriorSites] at hz
  rw [signedContent_of_nonneg μ i hy.le, hz] at hpos
  norm_num at hpos

/-- The lower exterior inequality in Lemma 4.4. -/
theorem lower_exterior_weight_bound {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin n) (hi : i.val = n - (negativeIndices μ).card) :
    μ i ≤ ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - 1 := by
  have hcut := lowerLevel_card_iff (signedContent μ) (signedContent_antitone μ hμ) (-1 / 2) i
  have hneg : signedContent μ i < -1 / 2 := hcut.mpr (by
    change n - (negativeIndices μ).card ≤ i.val; omega)
  have hy : site μ i < 0 := by
    by_contra hn
    rw [signedContent_of_nonneg μ i (le_of_not_gt hn)] at hneg
    have hg : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i).natAbs := le_max_left _ _
    linarith
  by_contra hn
  have hw : ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card ≤ μ i := by omega
  have hcard := centralSites_card μ
  have hPQ := exterior_counts_le μ
  have habs := Int.natCast_natAbs (site μ i)
  rw [abs_of_neg hy] at habs
  have hb : (site μ i).natAbs ≤ (centralSites μ).card + 1 := by
    rw [hcard]
    have hv : -site μ i ≤ ((n - (positiveIndices μ).card - (negativeIndices μ).card : ℕ) : ℤ) + 1 := by
      change -(μ i + (n : ℤ) - 1 - 2 * i.val) ≤ _
      omega
    rw [← habs] at hv
    exact_mod_cast hv
  have hsep (d : ℕ) (hd : d ∈ centralSites μ) : d < (site μ i).natAbs := by
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hd
    apply central_site_lt_exterior μ hμ j i
      (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
    rw [abs_of_neg (by linarith : signedContent μ i < 0)]
    linarith
  have hz := splitSymplecticExteriorSite_content_eq_zero (centralSites μ) (exteriorSites μ) hsep hb
  rw [centralSites_add_exteriorSites] at hz
  rw [signedContent_of_nonpos μ i hy.le, hz] at hneg
  norm_num at hneg

end ClassicalFPP.SectionFour
