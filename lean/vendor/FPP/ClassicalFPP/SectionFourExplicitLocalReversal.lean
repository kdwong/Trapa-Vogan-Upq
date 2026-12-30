import ClassicalFPP.SectionFourLocalReversalSites
import ClassicalFPP.SectionFourReversalSites

/-! The integral original compact row after reversal of one actual
unitary block on a positive signed-content factor. -/

noncomputable section
open scoped Classical

set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- Twice the orientation offset as an integer. -/
def unitaryOrientationStep (b : UnitaryBlock) : ℤ :=
  match b.shape with
  | .parallelogramPlus => 1
  | .parallelogramMinus => -1
  | _ => 0

theorem unitaryOrientationStep_cast (b : UnitaryBlock) :
    (unitaryOrientationStep b : ℝ) = 2 * b.orientationOffset := by
  cases h : b.shape <;> norm_num [unitaryOrientationStep, UnitaryBlock.orientationOffset, h]

theorem unitaryOrientationStep_bounds (b : UnitaryBlock) :
    -1 ≤ unitaryOrientationStep b ∧ unitaryOrientationStep b ≤ 1 := by
  cases h : b.shape <;> norm_num [unitaryOrientationStep, h]

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ)
  (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
  (k : Fin d.length)

/-- The literal original axes assigned to the block being reversed. -/
def contentLocalReversalAxes : Finset (Fin n) :=
  (Finset.univ.filter (fun t ↦ d.topBlock t = k)).image (contentLevelIndex c a) ∪
    (Finset.univ.filter (fun t ↦ d.bottomBlock t = k)).image (contentNegativeLevelIndex c a)

/-- Reversal subtracts the integer orientation step on the affected
original axes and fixes every complementary coordinate. -/
def contentLocalReversedRow (μ : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ μ i - if i ∈ contentLocalReversalAxes c a d k then unitaryOrientationStep (d.block k) else 0

theorem contentLocalReversalAxes_level (i : Fin n)
    (hi : i ∈ contentLocalReversalAxes c a d k) : c i = a ∨ c i = -a := by
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact Or.inl (contentLevelIndex_level c a t)
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
    exact Or.inr (contentNegativeLevelIndex_level c a t)

theorem contentNegativeLevelIndex_injective : Function.Injective (contentNegativeLevelIndex c a) := by
  intro t s h
  apply Fin.rev_injective
  exact (contentLevelIndex c (-a)).injective h

theorem contentLocalReversalAxes_top_iff (ha : 0 < a)
    (t : Fin (contentLevelIndexSet c a).card) :
    contentLevelIndex c a t ∈ contentLocalReversalAxes c a d k ↔ d.topBlock t = k := by
  constructor
  · intro ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp ht
      have he := (contentLevelIndex c a).injective hst
      exact he ▸ (Finset.mem_filter.mp hs).2
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ht
      have he := congrArg c hs
      rw [contentLevelIndex_level c a t, contentNegativeLevelIndex_level c a s] at he
      linarith
  · intro ht
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht⟩, rfl⟩)

theorem contentLocalReversalAxes_bottom_iff (ha : 0 < a)
    (t : Fin (contentLevelIndexSet c (-a)).card) :
    contentNegativeLevelIndex c a t ∈ contentLocalReversalAxes c a d k ↔ d.bottomBlock t = k := by
  constructor
  · intro ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp ht
      have he := congrArg c hs
      rw [contentLevelIndex_level c a s, contentNegativeLevelIndex_level c a t] at he
      linarith
    · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp ht
      have he := contentNegativeLevelIndex_injective c a hst
      exact he ▸ (Finset.mem_filter.mp hs).2
  · intro ht
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht⟩, rfl⟩)

theorem contentLocalReversedRow_outside (μ : Fin n → ℤ) (i : Fin n)
    (hi : i ∉ contentLocalReversalAxes c a d k) :
    contentLocalReversedRow c a d k μ i = μ i := by
  simp only [contentLocalReversedRow, if_neg hi, sub_zero]

theorem contentLocalReversedRow_outside_level (μ : Fin n → ℤ) (i : Fin n)
    (hp : c i ≠ a) (hn : c i ≠ -a) : contentLocalReversedRow c a d k μ i = μ i := by
  apply contentLocalReversedRow_outside
  intro hi
  exact (contentLocalReversalAxes_level c a d k i hi).elim hp hn

theorem contentLocalReversedRow_outside_abs_level (ha : 0 < a) (μ : Fin n → ℤ) (i : Fin n)
    (hi : |c i| ≠ a) : contentLocalReversedRow c a d k μ i = μ i :=
  contentLocalReversedRow_outside_level c a d k μ i
    (fun h ↦ hi (by rw [h, abs_of_pos ha])) (fun h ↦ hi (by rw [h, abs_neg, abs_of_pos ha]))

private theorem unitaryWeight_ext {p q : ℕ} {α β : UnitaryWeight p q}
    (ht : α.top = β.top) (hb : α.bottom = β.bottom) : α = β := by
  cases α
  cases β
  congr 1

/-- The explicitly constructed integral original row has precisely the
reversed prescribed unitary rows. No existence hypothesis on that row is used. -/
theorem contentLocalReversedRow_twistedWeight (ha : 0 < a) (μ : Fin n → ℤ)
    (hμ : contentLocalTwistedWeight c a μ = d.lowestWeight) :
    contentLocalTwistedWeight c a (contentLocalReversedRow c a d k μ) =
      (d.reversed k).lowestWeight := by
  apply unitaryWeight_ext
  · funext t
    rw [unitaryDatum_reversed_lowest_top, ← hμ]
    simp only [contentLocalTwistedWeight, contentLocalReversedRow,
      contentLocalReversalAxes_top_iff c a d k ha t]
    split_ifs <;> simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_zero, unitaryOrientationStep_cast] <;> ring
  · funext t
    rw [unitaryDatum_reversed_lowest_bottom, ← hμ]
    simp only [contentLocalTwistedWeight, contentLocalReversedRow,
      contentLocalReversalAxes_bottom_iff c a d k ha t]
    split_ifs <;> simp only [Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_natCast,
      Int.cast_one, Int.cast_zero, unitaryOrientationStep_cast] <;> ring

/-- The explicitly constructed original integral row preserves all
absolute shifted sites, including every complementary content level. -/
theorem contentLocalReversedRow_absoluteSites (hc : Antitone c) (ha : 0 < a)
    (hd : d.IsValid) (hk : (d.block k).IsParallelogram) (μ : Fin n → ℤ)
    (hμ : contentLocalTwistedWeight c a μ = d.lowestWeight) :
    absoluteSites (contentLocalReversedRow c a d k μ) = absoluteSites μ := by
  exact contentLocal_parallelogram_reversal_absoluteSites c hc a ha d k hd hk μ
    (contentLocalReversedRow c a d k μ) hμ
    (contentLocalReversedRow_twistedWeight c a d k ha μ hμ)
    (contentLocalReversedRow_outside_level c a d k μ)

/-- Each new absolute site on the two local fibres equals an old
absolute site on those same fibres. This comparison is obtained from
the actual reversed strings, with all multiplicities retained. -/
theorem contentLocalReversedRow_matching_absolute_site
    (hc : Antitone c) (ha : 0 < a) (hd : d.IsValid)
    (hk : (d.block k).IsParallelogram) (μ : Fin n → ℤ)
    (hμ : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (i : Fin n) (hi : c i = a ∨ c i = -a) :
    ∃ j : Fin n, (c j = a ∨ c j = -a) ∧
      (site (contentLocalReversedRow c a d k μ) i).natAbs = (site μ j).natAbs := by
  let ν := contentLocalReversedRow c a d k μ
  have hlocal : unitaryShiftedSites (contentLocalTwistedWeight c a ν) =
      unitaryShiftedSites (contentLocalTwistedWeight c a μ) := by
    rw [contentLocalReversedRow_twistedWeight c a d k ha μ hμ, hμ]
    exact unitaryParallelogram_reversed_shiftedSites d k hd hk
  have hlevel := congrArg (Multiset.map (fun z : ℝ ↦ |z - contentLocalSiteOffset c a|)) hlocal
  rw [contentLocalTwistedWeight_absolute_shiftedSites c hc a ha,
    contentLocalTwistedWeight_absolute_shiftedSites c hc a ha] at hlevel
  have hm : |(site ν i : ℝ)| ∈
      (contentLevelIndexSet c a).val.map (fun j ↦ |(site ν j : ℝ)|) +
        (contentLevelIndexSet c (-a)).val.map (fun j ↦ |(site ν j : ℝ)|) := by
    rcases hi with hi | hi
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨i,
        Finset.mem_val.mpr (by simpa only [contentLevelIndexSet, Finset.mem_filter,
          Finset.mem_univ, true_and] using hi), rfl⟩))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨i,
        Finset.mem_val.mpr (by simpa only [contentLevelIndexSet, Finset.mem_filter,
          Finset.mem_univ, true_and] using hi), rfl⟩))
  rw [hlevel] at hm
  rcases Multiset.mem_add.mp hm with hm | hm
  · obtain ⟨j, hj, he⟩ := Multiset.mem_map.mp hm
    refine ⟨j, Or.inl (by simpa only [contentLevelIndexSet, Finset.mem_filter,
      Finset.mem_univ, true_and] using Finset.mem_val.mp hj), ?_⟩
    apply Nat.cast_injective (R := ℝ)
    simpa only [Nat.cast_natAbs, Int.cast_abs] using he.symm
  · obtain ⟨j, hj, he⟩ := Multiset.mem_map.mp hm
    refine ⟨j, Or.inr (by simpa only [contentLevelIndexSet, Finset.mem_filter,
      Finset.mem_univ, true_and] using Finset.mem_val.mp hj), ?_⟩
    apply Nat.cast_injective (R := ℝ)
    simpa only [Nat.cast_natAbs, Int.cast_abs] using he.symm

/-- The explicitly reversed row has the same signed-content parameter
as the original row. The proof uses the actual local multiset identity
and the fact that its integral coordinate change has absolute value at most one. -/
theorem contentLocalReversedRow_signedContent
    (hc : Antitone c) (ha : 0 < a) (hd : d.IsValid)
    (hk : (d.block k).IsParallelogram) (μ : Fin n → ℤ)
    (hcontents : c = signedContent μ)
    (hμ : contentLocalTwistedWeight c a μ = d.lowestWeight) :
    signedContent (contentLocalReversedRow c a d k μ) = c := by
  let ν := contentLocalReversedRow c a d k μ
  have habs : absoluteSites ν = absoluteSites μ :=
    contentLocalReversedRow_absoluteSites c a d k hc ha hd hk μ hμ
  have he := unitaryOrientationStep_bounds (d.block k)
  have hs (i : Fin n) : site ν i = site μ i -
      if i ∈ contentLocalReversalAxes c a d k then unitaryOrientationStep (d.block k) else 0 := by
    simp only [ν, site, contentLocalReversedRow]
    ring
  have hlocal (i : Fin n) (hi : c i = a ∨ c i = -a) : |signedContent ν i| = a := by
    obtain ⟨j, hj, hij⟩ := contentLocalReversedRow_matching_absolute_site c a d k
      hc ha hd hk μ hμ i hi
    calc
      |signedContent ν i| = splitSymplecticContent (absoluteSites ν) (site ν i).natAbs :=
        abs_signedContent ν i
      _ = splitSymplecticContent (absoluteSites μ) (site μ j).natAbs := by rw [habs, hij]
      _ = |signedContent μ j| := (abs_signedContent μ j).symm
      _ = a := by
        rw [← hcontents]
        rcases hj with hj | hj <;> simp only [hj, abs_neg, abs_of_pos ha]
  funext i
  by_cases hp : c i = a
  · have hip : 0 < signedContent μ i := by rw [← hcontents, hp]; exact ha
    have hy := site_pos_of_signedContent_pos μ i hip
    have hy' : 0 ≤ site ν i := by rw [hs]; split_ifs <;> omega
    have hsigned : 0 ≤ signedContent ν i := by
      rw [signedContent_of_nonneg ν i hy']
      exact le_max_left _ _
    have h := hlocal i (Or.inl hp)
    rw [abs_of_nonneg hsigned] at h
    exact h.trans hp.symm
  by_cases hn : c i = -a
  · have hin : signedContent μ i < 0 := by rw [← hcontents, hn]; linarith
    have hy := site_neg_of_signedContent_neg μ i hin
    have hy' : site ν i ≤ 0 := by rw [hs]; split_ifs <;> omega
    have hsigned : signedContent ν i ≤ 0 := by
      rw [signedContent_of_nonpos ν i hy']
      exact neg_nonpos.mpr (le_max_left _ _)
    have h := hlocal i (Or.inr hn)
    rw [abs_of_nonpos hsigned] at h
    rw [hn]
    linarith
  · have hi : ν i = μ i := contentLocalReversedRow_outside_level c a d k μ i hp hn
    have hsite : site ν i = site μ i := by simp only [site, hi]
    change signedContent ν i = c i
    rw [hcontents, signedContent, hsite, habs]
    rfl

end ClassicalFPP.SectionFour
