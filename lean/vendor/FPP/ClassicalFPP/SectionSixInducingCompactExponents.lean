import ClassicalFPP.SectionFourUnitarySplitReflection

/-! Integral compact exponents of the normalized unitary inducing
coefficient, derived from the original valid block datum. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open SectionFour

def unitaryTwiceLeviContent {p q : ℕ} (d : UnitaryBlockDatum p q) (k : Fin d.length) : ℤ :=
  (d.block k).twiceContent -
    (∑ j : Fin d.length, if j < k then
      ((d.block j).topSize + (d.block j).bottomSize : ℤ) else 0) +
    ∑ j : Fin d.length, if k < j then
      ((d.block j).topSize + (d.block j).bottomSize : ℤ) else 0

theorem unitaryTwiceLeviContent_cast {p q : ℕ} (d : UnitaryBlockDatum p q) (k : Fin d.length) :
    (unitaryTwiceLeviContent d k : ℝ) = 2 * d.leviContent k := by
  simp only [unitaryTwiceLeviContent, Int.cast_add, Int.cast_sub, Int.cast_sum,
    Int.cast_ite, Int.cast_natCast, Int.cast_zero]
  unfold UnitaryBlockDatum.leviContent UnitaryBlock.content UnitaryBlockDatum.rhoRadical
  ring

private def unitaryNoncompactShiftInteger {p q : ℕ} (d : UnitaryBlockDatum p q)
    (topRow : Bool) (k : Fin d.length) : ℤ :=
  (∑ j : Fin d.length, if j < k then
    ((if topRow then (d.block j).bottomSize else (d.block j).topSize : ℕ) : ℤ) else 0) -
  ∑ j : Fin d.length, if k < j then
    ((if topRow then (d.block j).bottomSize else (d.block j).topSize : ℕ) : ℤ) else 0

private theorem unitaryNoncompactShiftInteger_cast {p q : ℕ} (d : UnitaryBlockDatum p q)
    (topRow : Bool) (k : Fin d.length) :
    (unitaryNoncompactShiftInteger d topRow k : ℝ) = d.noncompactShift topRow k := by
  simp [unitaryNoncompactShiftInteger, UnitaryBlockDatum.noncompactShift]

/-- The central coefficient on an unmatched compact coordinate is
integral as a consequence of the actual prescribed integral lowest type. -/
theorem unitaryLeviContent_integral_of_unmatched {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (k : Fin d.length) (hne : (d.block k).topSize ≠ (d.block k).bottomSize) :
    ∃ m : ℤ, d.leviContent k = (m : ℝ) := by
  rcases hd with ⟨hblocks, _, htop, hbottom, _, _, hweight⟩
  have hoff : (d.block k).orientationOffset = 0 := by
    have h := (hblocks k).2.1
    cases hs : (d.block k).shape <;> simp only [hs] at h
    · exact (hne h).elim
    · exact (hne h).elim
    · exact (hne h).elim
    · simp [UnitaryBlock.orientationOffset, hs]
  by_cases hpos : 0 < (d.block k).topSize
  · have hcard : 0 < (Finset.univ.filter fun i ↦ d.topBlock i = k).card := by rw [htop]; exact hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
    have hik := (Finset.mem_filter.mp hi).2
    obtain ⟨m, hm⟩ := hweight.2.2.1 i
    change (d.block (d.topBlock i)).content - d.rhoRadical (d.topBlock i) +
      (d.block (d.topBlock i)).orientationOffset + d.noncompactShift true (d.topBlock i) = (m : ℝ) at hm
    rw [hik, hoff, add_zero, ← unitaryNoncompactShiftInteger_cast] at hm
    refine ⟨m - unitaryNoncompactShiftInteger d true k, ?_⟩
    rw [Int.cast_sub]
    change (d.block k).content - d.rhoRadical k = _
    linarith
  · have hbottompos : 0 < (d.block k).bottomSize := by have h := (hblocks k).1; omega
    have hcard : 0 < (Finset.univ.filter fun i ↦ d.bottomBlock i = k).card := by rw [hbottom]; exact hbottompos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
    have hik := (Finset.mem_filter.mp hi).2
    obtain ⟨m, hm⟩ := hweight.2.2.2 i
    change (d.block (d.bottomBlock i)).content - d.rhoRadical (d.bottomBlock i) -
      (d.block (d.bottomBlock i)).orientationOffset + d.noncompactShift false (d.bottomBlock i) = (m : ℝ) at hm
    rw [hik, hoff, sub_zero, ← unitaryNoncompactShiftInteger_cast] at hm
    refine ⟨m - unitaryNoncompactShiftInteger d false k, ?_⟩
    rw [Int.cast_sub]
    change (d.block k).content - d.rhoRadical k = _
    linarith

/-- Every valid unitary block datum has the complete prescribed integer
compact exponents, on paired and unmatched coordinates simultaneously. -/
theorem exists_unitary_inducing_compact_exponents {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (e : Fin (p + q) ≃ d.SplitSlot) :
    ∃ a : Fin (p + q) → ℤ, HasUnitaryCompactExponents e a := by
  have hlocal (i : Fin (p + q)) : ∃ m : ℤ,
      if (e i).2.val < min (d.block (e i).1).topSize (d.block (e i).1).bottomSize then
        (m : ℝ) = 2 * d.leviContent (e i).1
      else if (d.block (e i).1).topSize ≠ (d.block (e i).1).bottomSize ∧
          (e i).2.val = min (d.block (e i).1).topSize (d.block (e i).1).bottomSize then
        (m : ℝ) = d.leviContent (e i).1
      else m = 0 := by
    split_ifs with hi hu
    · exact ⟨unitaryTwiceLeviContent d (e i).1, unitaryTwiceLeviContent_cast d (e i).1⟩
    · obtain ⟨m, hm⟩ := unitaryLeviContent_integral_of_unmatched d hd (e i).1 hu.1
      exact ⟨m, hm.symm⟩
    · exact ⟨0, rfl⟩
  choose a ha using hlocal
  exact ⟨a, ha⟩

end ClassicalFPP.SectionSix
