import ClassicalFPP.SectionSixPairing

/-! The unmatched compact string of Lemma 6.3, computed on the original
dominant orthogonal rows in every parity. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem original_unmatched_rawContent {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε) :
    let u := zeroLength α
    let v := zeroLength β
    let s := retainedRank β u ε δ
    let hs := (retainedRank_bounds hβ hdim).2.2
    let hv := (retainedRank_bounds hβ hdim).1
    let σ := (ε - δ) + (δ - ε)
    let r := pairPosition β hs hv σ
    ∀ t : ℕ, 1 ≤ t → t ≤ u - v - (δ - ε) → (∀ i, r i ≠ t) →
      rawContent (sites α β ε δ) (((ε : ℝ) + δ) / 2)
        (2 * (v + (δ - ε) + t - 1) + ε) =
          (σ : ℝ) / 2 + ((t : ℝ) - 1) - ((Finset.univ.filter fun i ↦ r i < t).card : ℝ) := by
  intro u v s hs hv σ r t ht₀ ht₁ hun
  let w := v + (δ - ε)
  let B := 2 * (w + t - 1) + ε
  have hw : w ≤ u := by dsimp [w, v, u]; omega
  have hwt : 1 ≤ w + t := by omega
  have hBU : B < 2 * u + ε := by dsimp [B, w]; omega
  have hindex : w + t - 1 < u := by
    have hw' : v + (δ - ε) ≤ u := hw
    dsimp [w]
    omega
  have hBA : B ∈ rowSites α ε := by
    rw [rowSites_split α (SectionFive.zeroLength_le α)]
    have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
    rw [hz, zero_rowSites]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr
      ⟨w + t - 1, Multiset.mem_range.mpr hindex, rfl⟩))
  have hcountA : (rowSites α ε).count B = 1 := by
    have := row_count_le_one (ε := ε) hα B
    have := Multiset.one_le_count_iff_mem.mpr hBA
    omega
  have hbalance : (2 : ℝ) * ((rowSites α ε).filter (· < B)).card + ε = (B : ℝ) := by
    have h := original_zero_tail_counts hα hε hBU
    rw [hcountA] at h
    exact_mod_cast (show 2 * ((rowSites α ε).filter (· < B)).card + ε = B by omega)
  have hparameters := original_pair_parameters hβ hs hv rfl hε hδ
  have hpair (i : Fin (s - v)) : site β δ (positiveIndex hs hv i) =
      2 * (w + r i - 1) + ε + pairParity β hs hv σ i := hparameters.2.1 i
  have hpar (i : Fin (s - v)) : pairParity β hs hv σ i ≤ 1 := hparameters.1 i
  have hpos (i : Fin (s - v)) : 1 ≤ r i := pairPosition_pos β hs hv σ i
  have hprefix (x) (hx : x ∈ prefixSites β δ s) : B < x := by
    have := prefix_retained_lower hβ hx
    omega
  have hfE : (prefixSites β δ s).filter (· < B) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ (hprefix x hx).asymm
  have hcE : (prefixSites β δ s).count B = 0 :=
    Multiset.count_eq_zero.mpr fun hx ↦ (lt_irrefl _) (hprefix B hx)
  have hzbelow (x) (hx : x ∈ zeroSites v δ) : x < B := by
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    have hj := Multiset.mem_range.mp hj
    dsimp [B, w]
    omega
  have hfZ : (zeroSites v δ).filter (· < B) = zeroSites v δ :=
    Multiset.filter_eq_self.mpr hzbelow
  have hcZ : (zeroSites v δ).count B = 0 :=
    Multiset.count_eq_zero.mpr fun hx ↦ (lt_irrefl _) (hzbelow B hx)
  have hfP : ((positiveSites β δ hs hv).filter (· < B)).card =
      (Finset.univ.filter fun i ↦ r i < t).card := by
    unfold positiveSites
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter (fun i ↦ site β δ (positiveIndex hs hv i) < B)).card = _
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hp := hpair i
    have he := hpar i
    have hr := hpos i
    have hn := hun i
    dsimp [B]
    omega
  have hcP : (positiveSites β δ hs hv).count B = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hm
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
    have hp := hpair i
    have he := hpar i
    have hr := hpos i
    have hn := hun i
    dsimp [B] at hi
    omega
  have hbelowβ : ((rowSites β δ).filter (· < B)).card =
      v + (Finset.univ.filter fun i ↦ r i < t).card := by
    rw [original_second_row_split hβ hs hv rfl, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add, hfE, hfP, hfZ]
    simp [zeroSites, add_comm]
  have hcountβ : (rowSites β δ).count B = 0 := by
    rw [original_second_row_split hβ hs hv rfl, Multiset.count_add, Multiset.count_add,
      hcE, hcP, hcZ]
  have hBval : (B : ℝ) = 2 * ((w : ℝ) + t - 1) + ε := by
    simp only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hwt, Nat.cast_one]
  have hwval : (w : ℝ) = (v : ℝ) + ((δ - ε : ℕ) : ℝ) := by simp [w]
  have hparity : (2 : ℝ) * ((δ - ε : ℕ) : ℝ) + ε = (δ : ℝ) + σ := by
    exact_mod_cast (show 2 * (δ - ε) + ε = δ + σ by dsimp [σ]; omega)
  change rawContent (sites α β ε δ) _ B = _
  simp only [rawContent, sites, Multiset.filter_add, Multiset.card_add, Multiset.count_add,
    hcountA, hcountβ, hbelowβ, add_zero, Nat.sub_self, Nat.cast_zero, zero_div,
    sub_zero, Nat.cast_add]
  linarith

/-- The actual unmatched original sites, in increasing order, have
contents `σ/2, σ/2+1, …, d/2-1`. No residual profile is assumed. -/
theorem original_unmatched_enumeration {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε) :
    let u := zeroLength α
    let v := zeroLength β
    let s := retainedRank β u ε δ
    let hs := (retainedRank_bounds hβ hdim).2.2
    let hv := (retainedRank_bounds hβ hdim).1
    let σ := (ε - δ) + (δ - ε)
    let r := pairPosition β hs hv σ
    ∃ E : Fin (u - s - (δ - ε)) ≃o
        ↥(Finset.Icc 1 (u - v - (δ - ε)) \ Finset.univ.image r),
      ∀ j, content (sites α β ε δ) (((ε : ℝ) + δ) / 2)
        (2 * (v + (δ - ε) + (E j).val - 1) + ε) = (σ : ℝ) / 2 + j.val := by
  intro u v s hs hv σ r
  let P := u - v - (δ - ε)
  let T := Finset.univ.image r
  have hr := (original_pair_position_bounds hβ hε hδ hdim).1
  have hb := (original_pair_position_bounds hβ hε hδ hdim).2
  change StrictMono r at hr
  change ∀ i, 1 ≤ r i ∧ r i ≤ P at hb
  have hT : T ⊆ Finset.Icc 1 P := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_Icc.mpr (hb i)
  have hcard : T.card = s - v := by
    calc
      T.card = (Finset.univ : Finset (Fin (s - v))).card :=
        Finset.card_image_of_injective _ hr.injective
      _ = s - v := by simp
  have hlen : P - T.card = u - s - (δ - ε) := by
    have hcap := (retainedRank_bounds hβ hdim).2.1
    have hvs : v ≤ s := hv
    dsimp [P, v, s] at *
    rw [hcard]
    omega
  have hex := splitSymplectic_plateau_unmatched_enumeration P T hT
  rw [hlen] at hex
  obtain ⟨E, hE⟩ := hex
  refine ⟨E, fun j ↦ ?_⟩
  have hu := Finset.mem_sdiff.mp (E j).property
  obtain ⟨ht₀, ht₁⟩ := Finset.mem_Icc.mp hu.1
  have hun (i) : r i ≠ (E j).val := fun he ↦ hu.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
  have hraw := original_unmatched_rawContent hα hβ hε hδ hdim (E j).val ht₀ ht₁ hun
  have hc : (T.filter (· < (E j).val)).card =
      (Finset.univ.filter fun i ↦ r i < (E j).val).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hr.injective]
  have henum := hE j
  rw [hc] at henum
  have hbound : (Finset.univ.filter fun i ↦ r i < (E j).val).card ≤ (E j).val := by
    have hsub : T.filter (· < (E j).val) ⊆ Finset.range (E j).val := by
      intro t ht
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    have h := Finset.card_le_card hsub
    rw [hc, Finset.card_range] at h
    exact h
  have he' : ((E j).val : ℝ) -
      ((Finset.univ.filter fun i ↦ r i < (E j).val).card : ℝ) = j.val + 1 := by
    have h := congrArg (fun t : ℕ ↦ (t : ℝ)) henum
    simpa only [Nat.cast_sub hbound, Nat.cast_add, Nat.cast_one] using h
  have hval : rawContent (sites α β ε δ) (((ε : ℝ) + δ) / 2)
      (2 * (v + (δ - ε) + (E j).val - 1) + ε) = (σ : ℝ) / 2 + j.val := by
    linarith only [hraw, he']
  unfold content
  rw [hval]
  exact max_eq_right (by positivity)

end ClassicalFPP.SectionSix
