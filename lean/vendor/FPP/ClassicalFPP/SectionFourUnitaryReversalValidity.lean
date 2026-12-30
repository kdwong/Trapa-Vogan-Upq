import ClassicalFPP.UnitaryBlockRows
import ClassicalFPP.SectionFourUnitaryReversalSites
import ClassicalFPP.SectionFourExplicitLocalReversal

/-! Reversal preserves validity of the unitary block datum, including
dominance and integrality of the prescribed compact rows. -/

noncomputable section
open scoped Classical BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- Shape validity, increasing contents, the compact block assignments,
and integral prescribed rows already imply row dominance. -/
theorem unitaryDatum_lowest_dominant_of_integral {p q : ℕ}
    (d : UnitaryBlockDatum p q)
    (hshape : ∀ k, (d.block k).IsValid)
    (hc : StrictMono (fun k ↦ (d.block k).content))
    (hcardTop : ∀ k, (Finset.univ.filter (fun i ↦ d.topBlock i = k)).card = (d.block k).topSize)
    (hcardBottom : ∀ k, (Finset.univ.filter (fun i ↦ d.bottomBlock i = k)).card = (d.block k).bottomSize)
    (hTop : Antitone d.topBlock) (hBottom : Antitone d.bottomBlock)
    (hiTop : ∀ i, ∃ z : ℤ, d.lowestWeight.top i = z)
    (hiBottom : ∀ i, ∃ z : ℤ, d.lowestWeight.bottom i = z) :
    d.lowestWeight.IsDominantIntegral := by
  have mono := d.entry_mono_of_integral
    ⟨hshape, hc, hcardTop, hcardBottom, hiTop, hiBottom⟩
  exact ⟨(mono true).comp_antitone hTop, (mono false).comp_antitone hBottom, hiTop, hiBottom⟩

/-- A valid block remains valid under orientation reversal. In
particular, exponent inequalities are unchanged. -/
theorem unitaryBlock_reversed_isValid (b : UnitaryBlock) (hb : b.IsValid) :
    b.reversed.IsValid := by
  cases hs : b.shape <;>
    simpa only [UnitaryBlock.IsValid, UnitaryBlock.reversed, hs] using hb

/-- Reversal preserves the integral character lattice of both compact rows. -/
theorem unitaryDatum_reversed_lowest_integral {p q : ℕ}
    (d : UnitaryBlockDatum p q) (k : Fin d.length) (hd : d.IsValid) :
    (∀ i, ∃ z : ℤ, (d.reversed k).lowestWeight.top i = z) ∧
      ∀ j, ∃ z : ℤ, (d.reversed k).lowestWeight.bottom j = z := by
  constructor
  · intro i
    obtain ⟨z, hz⟩ := hd.2.2.2.2.2.2.2.2.1 i
    refine ⟨z - if d.topBlock i = k then unitaryOrientationStep (d.block k) else 0, ?_⟩
    rw [unitaryDatum_reversed_lowest_top, hz]
    by_cases hi : d.topBlock i = k <;>
      simp only [hi, if_true, if_false, Int.cast_sub, Int.cast_zero, unitaryOrientationStep_cast]
  · intro j
    obtain ⟨z, hz⟩ := hd.2.2.2.2.2.2.2.2.2 j
    refine ⟨z + if d.bottomBlock j = k then unitaryOrientationStep (d.block k) else 0, ?_⟩
    rw [unitaryDatum_reversed_lowest_bottom, hz]
    by_cases hj : d.bottomBlock j = k <;>
      simp only [hj, if_true, if_false, Int.cast_add, Int.cast_zero, unitaryOrientationStep_cast]

/-- Reversal preserves all validity conditions of a unitary block
datum. No restriction on paired exponents is needed for this assertion. -/
theorem unitaryDatum_reversed_isValid {p q : ℕ}
    (d : UnitaryBlockDatum p q) (k : Fin d.length) (hd : d.IsValid) :
    (d.reversed k).IsValid := by
  have hs (j : Fin d.length) : ((d.reversed k).block j).IsValid := by
    change (if j = k then (d.block j).reversed else d.block j).IsValid
    split_ifs
    · exact unitaryBlock_reversed_isValid (d.block j) (hd.1 j)
    · exact hd.1 j
  have hc : StrictMono (fun j ↦ ((d.reversed k).block j).content) := by
    intro a b hab
    change ((d.reversed k).block a).content < ((d.reversed k).block b).content
    rw [unitaryDatum_reversed_content, unitaryDatum_reversed_content]
    exact hd.2.1 hab
  have ht (j : Fin d.length) :
      (Finset.univ.filter (fun i ↦ (d.reversed k).topBlock i = j)).card =
        ((d.reversed k).block j).topSize := by
    rw [unitaryDatum_reversed_topSize]
    change (Finset.univ.filter (fun i ↦ d.topBlock i = j)).card = (d.block j).topSize
    exact hd.2.2.1 j
  have hb (j : Fin d.length) :
      (Finset.univ.filter (fun i ↦ (d.reversed k).bottomBlock i = j)).card =
        ((d.reversed k).block j).bottomSize := by
    rw [unitaryDatum_reversed_bottomSize]
    change (Finset.univ.filter (fun i ↦ d.bottomBlock i = j)).card = (d.block j).bottomSize
    exact hd.2.2.2.1 j
  have hi := unitaryDatum_reversed_lowest_integral d k hd
  exact ⟨hs, hc, ht, hb, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    unitaryDatum_lowest_dominant_of_integral (d.reversed k) hs hc ht hb
      hd.2.2.2.2.1 hd.2.2.2.2.2.1 hi.1 hi.2⟩

end ClassicalFPP.SectionFour
