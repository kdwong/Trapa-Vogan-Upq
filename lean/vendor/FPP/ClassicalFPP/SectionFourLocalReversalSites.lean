import ClassicalFPP.SectionFourLocalShiftedSites
import ClassicalFPP.SectionFourUnitaryReversalSites

/-! Absolute shifted sites for an isolated positive factor of the original
signed-content Levi, with all complementary axes retained. -/

noncomputable section
open scoped Classical

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

/-- The two native twisted rows on the actual axes of a positive level.
The positive axes are increasing and the negative axes are decreasing. -/
def contentLocalTwistedWeight (c : Fin n → ℝ) (a : ℝ) (μ : Fin n → ℤ) :
    UnitaryWeight (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card where
  top t := ((μ (contentLevelIndex c a t) + (n : ℤ) + 1 -
    symplecticRadicalWeightCoefficient c (contentLevelIndex c a t) : ℤ) : ℝ)
  bottom t := ((-μ (contentNegativeLevelIndex c a t) + (n : ℤ) + 1 +
    symplecticRadicalWeightCoefficient c (contentNegativeLevelIndex c a t) : ℤ) : ℝ)

theorem contentLocalTwistedWeight_top_site
    (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ) (ha : 0 < a)
    (μ : Fin n → ℤ) (t : Fin (contentLevelIndexSet c a).card) :
    unitaryTopSite (contentLocalTwistedWeight c a μ) t =
      (site μ (contentLevelIndex c a t) : ℝ) + contentLocalSiteOffset c a := by
  have h := congrArg (fun z : ℤ ↦ (z : ℝ))
    (contentLocal_top_shifted_site c hc a ha μ t)
  simp only [unitaryTopSite, contentLocalTwistedWeight, Int.cast_add,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat] at h ⊢
  linarith

theorem contentLocalTwistedWeight_bottom_site
    (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ) (ha : 0 < a)
    (μ : Fin n → ℤ) (t : Fin (contentLevelIndexSet c (-a)).card) :
    unitaryBottomSite (contentLocalTwistedWeight c a μ) t =
      -(site μ (contentNegativeLevelIndex c a t) : ℝ) + contentLocalSiteOffset c a := by
  have h := congrArg (fun z : ℤ ↦ (z : ℝ))
    (contentLocal_bottom_shifted_site c hc a ha μ t)
  simp only [unitaryBottomSite, contentLocalTwistedWeight, Int.cast_add,
    Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    Int.cast_ofNat] at h ⊢
  linarith

private theorem contentLevelIndex_map (c : Fin n → ℝ) (a : ℝ) (f : Fin n → ℝ) :
    Finset.univ.val.map (fun t ↦ f (contentLevelIndex c a t)) =
      (contentLevelIndexSet c a).val.map f := by
  have h : Finset.univ.val.map (contentLevelIndex c a) = (contentLevelIndexSet c a).val :=
    congrArg Finset.val (Finset.map_orderEmbOfFin_univ (contentLevelIndexSet c a) rfl)
  rw [← h, Multiset.map_map]
  rfl

private theorem contentNegativeLevelIndex_map (c : Fin n → ℝ) (a : ℝ) (f : Fin n → ℝ) :
    Finset.univ.val.map (fun t ↦ f (contentNegativeLevelIndex c a t)) =
      (contentLevelIndexSet c (-a)).val.map f := by
  rw [← contentLevelIndex_map c (-a) f]
  change Finset.univ.val.map ((fun t ↦ f (contentLevelIndex c (-a) t)) ∘ Fin.revPerm) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Subtracting the common exterior-axis offset identifies the local
absolute shifted sites, including repeated coordinates. -/
theorem contentLocalTwistedWeight_absolute_shiftedSites
    (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) :
    (unitaryShiftedSites (contentLocalTwistedWeight c a μ)).map
        (fun z : ℝ ↦ |z - contentLocalSiteOffset c a|) =
      (contentLevelIndexSet c a).val.map (fun i ↦ |(site μ i : ℝ)|) +
        (contentLevelIndexSet c (-a)).val.map (fun i ↦ |(site μ i : ℝ)|) := by
  simp only [unitaryShiftedSites, Multiset.map_add, Multiset.map_map, Function.comp_def,
    contentLocalTwistedWeight_top_site c hc a ha,
    contentLocalTwistedWeight_bottom_site c hc a ha, add_sub_cancel_right, abs_neg]
  rw [contentLevelIndex_map c a (fun i ↦ |(site μ i : ℝ)|),
    contentNegativeLevelIndex_map c a (fun i ↦ |(site μ i : ℝ)|)]

/-- A local shifted-multiset identity suffices for the original absolute
site identity when the complement of the two signed fibres is fixed. -/
theorem contentLocal_shiftedSites_eq_absoluteSites
    (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ) (ha : 0 < a)
    (μ ν : Fin n → ℤ)
    (hlocal : unitaryShiftedSites (contentLocalTwistedWeight c a ν) =
      unitaryShiftedSites (contentLocalTwistedWeight c a μ))
    (houtside : ∀ i, c i ≠ a → c i ≠ -a → ν i = μ i) :
    absoluteSites ν = absoluteSites μ := by
  have hd : Disjoint (contentLevelIndexSet c a) (contentLevelIndexSet c (-a)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    linarith
  let S := (contentLevelIndexSet c a).disjUnion (contentLevelIndexSet c (-a)) hd
  have hlevel := congrArg (Multiset.map (fun z : ℝ ↦ |z - contentLocalSiteOffset c a|)) hlocal
  rw [contentLocalTwistedWeight_absolute_shiftedSites c hc a ha,
    contentLocalTwistedWeight_absolute_shiftedSites c hc a ha] at hlevel
  have he : Finset.univ.val.map (fun i ↦ |(site ν i : ℝ)|) =
      Finset.univ.val.map (fun i ↦ |(site μ i : ℝ)|) := by
    apply full_axis_multiset_eq_of_level_and_complement S _ _
    · change ((contentLevelIndexSet c a).val + (contentLevelIndexSet c (-a)).val).map _ =
        ((contentLevelIndexSet c a).val + (contentLevelIndexSet c (-a)).val).map _
      simpa only [Multiset.map_add] using hlevel
    · intro i hi
      have hn : c i ≠ a ∧ c i ≠ -a := by
        simpa only [S, Finset.mem_disjUnion, contentLevelIndexSet, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or] using hi
      rw [site, site, houtside i hn.1 hn.2]
  apply Multiset.map_injective (f := fun k : ℕ ↦ (k : ℝ)) Nat.cast_injective
  simpa only [absoluteSites, Multiset.map_map, Function.comp_def, Nat.cast_natAbs,
    Int.cast_abs] using he

/-- Reversal of an actual balanced block in an isolated positive Levi
factor preserves the full original absolute-site multiset. -/
theorem contentLocal_balanced_reversal_absoluteSites
    (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid)
    (hbal : (d.block k).topSize = (d.block k).bottomSize)
    (μ ν : Fin n → ℤ)
    (hμ : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (hν : contentLocalTwistedWeight c a ν = (d.reversed k).lowestWeight)
    (houtside : ∀ i, c i ≠ a → c i ≠ -a → ν i = μ i) :
    absoluteSites ν = absoluteSites μ := by
  apply contentLocal_shiftedSites_eq_absoluteSites c hc a ha μ ν _ houtside
  rw [hμ, hν]
  exact unitaryDatum_reversed_shiftedSites d k hd hbal

/-- The same identity for every parallelogram block, with no numerical
restriction on its split exponents. The representation isomorphism has
its separate nonzero-exponent hypothesis. -/
theorem contentLocal_parallelogram_reversal_absoluteSites
    (c : Fin n → ℝ) (hc : Antitone c) (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (μ ν : Fin n → ℤ)
    (hμ : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (hν : contentLocalTwistedWeight c a ν = (d.reversed k).lowestWeight)
    (houtside : ∀ i, c i ≠ a → c i ≠ -a → ν i = μ i) :
    absoluteSites ν = absoluteSites μ := by
  apply contentLocal_shiftedSites_eq_absoluteSites c hc a ha μ ν _ houtside
  rw [hμ, hν]
  exact unitaryParallelogram_reversed_shiftedSites d k hd hk

end ClassicalFPP.SectionFour
