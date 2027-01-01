import ClassicalFPP.SectionFourUnitaryBlockSites
import ClassicalFPP.SectionFourUnitaryBlockProgressionContent

/-! Recovery of the block content from the complete shifted-site multiset. -/

noncomputable section
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- Earlier blocks contribute their full cardinality to the count of
smaller sites; later blocks contribute nothing. -/
theorem unitarySiteContent_ordered_sum {L : ℕ} (S : Fin L → Multiset ℝ)
    (k : Fin L) (x : ℝ)
    (hbelow : ∀ j, j < k → ∀ y ∈ S j, y < x)
    (habove : ∀ j, k < j → ∀ y ∈ S j, x < y) :
    unitarySiteContent (∑ j, S j) x = unitarySiteContent (S k) x -
      ∑ j : Fin L, if j < k then ((S j).card : ℝ) else 0 := by
  have hf (s : Finset (Fin L)) :
      (((∑ j ∈ s, S j).filter (· < x)).card) =
        ∑ j ∈ s, ((S j).filter (· < x)).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => simp [hj, Multiset.filter_add, ih]
  have hc (s : Finset (Fin L)) :
      (∑ j ∈ s, S j).count x = ∑ j ∈ s, (S j).count x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => simp [hj, ih]
  have hfj (j : Fin L) :
      ((S j).filter (· < x)).card =
        (if j < k then (S j).card else 0) +
          (if j = k then ((S k).filter (· < x)).card else 0) := by
    rcases lt_trichotomy j k with hj | rfl | hj
    · rw [Multiset.filter_eq_self.mpr (hbelow j hj)]
      simp [hj, hj.ne]
    · simp
    · have he : (S j).filter (· < x) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro y hy
        exact not_lt_of_gt (habove j hj y hy)
      rw [he]
      simp [hj.not_gt, hj.ne.symm]
  have hcj (j : Fin L) : (S j).count x = if j = k then (S k).count x else 0 := by
    by_cases hj : j = k
    · simp [hj]
    · rw [if_neg hj]
      apply Multiset.count_eq_zero.mpr
      intro hx
      rcases lt_or_gt_of_ne hj with hj | hj
      · exact (lt_irrefl x) (hbelow j hj x hx)
      · exact (lt_irrefl x) (habove j hj x hx)
  have hfilter : ((∑ j, S j).filter (· < x)).card =
      (∑ j : Fin L, if j < k then (S j).card else 0) + ((S k).filter (· < x)).card := by
    rw [hf]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ hfj j)]
    rw [Finset.sum_add_distrib]
    simp
  have hcount : (∑ j, S j).count x = (S k).count x := by
    rw [hc]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ hcj j)]
    simp
  unfold unitarySiteContent
  rw [hfilter, hcount]
  simp only [Nat.cast_add, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero]
  ring

theorem unitaryDatum_siteContent_block {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (k : Fin d.length) (x : ℝ)
    (hx : x ∈ unitaryBlockSites (d.block k) ((d.block k).content + d.rhoRadical k)) :
    unitarySiteContent (unitaryShiftedSites d.lowestWeight) x =
      (d.block k).content - ((p : ℝ) + q + 1) / 2 := by
  let S := fun j : Fin d.length ↦ unitaryBlockSites (d.block j)
    ((d.block j).content + d.rhoRadical j)
  have hbelow : ∀ j, j < k → ∀ y ∈ S j, y < x := by
    intro j hj y hy
    exact unitaryDatum_blockSites_strict_order d hd j k hj y x hy hx
  have habove : ∀ j, k < j → ∀ y ∈ S j, x < y := by
    intro j hj y hy
    exact unitaryDatum_blockSites_strict_order d hd k j hj x y hx hy
  rw [unitaryDatum_shiftedSites_blocks d hd]
  change unitarySiteContent (∑ j, S j) x = _
  rw [unitarySiteContent_ordered_sum S k x hbelow habove]
  change unitarySiteContent (unitaryBlockSites (d.block k)
      ((d.block k).content + d.rhoRadical k)) x -
    (∑ j : Fin d.length, if j < k then ((S j).card : ℝ) else 0) = _
  rw [unitaryBlockSites_siteContent (d.block k) (hd.1 k) _ x hx,
    unitaryDatum_rhoRadical_lowerSize d hd k]
  have hcard : (∑ j : Fin d.length, if j < k then ((S j).card : ℝ) else 0) =
      unitaryDatumLowerSize d k := by
    simp only [S, unitaryBlockSites_card, Nat.cast_add, unitaryDatumLowerSize]
  rw [hcard]
  ring

/-- All multiplicities in both compact rows are retained in the content count. -/
theorem unitaryDatum_topSite_content {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (i : Fin p) :
    unitarySiteContent (unitaryShiftedSites d.lowestWeight) (unitaryTopSite d.lowestWeight i) =
      (d.block (d.topBlock i)).content - ((p : ℝ) + q + 1) / 2 :=
  unitaryDatum_siteContent_block d hd (d.topBlock i) _ (unitaryDatum_topSite_mem_block d hd i)

theorem unitaryDatum_bottomSite_content {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (i : Fin q) :
    unitarySiteContent (unitaryShiftedSites d.lowestWeight) (unitaryBottomSite d.lowestWeight i) =
      (d.block (d.bottomBlock i)).content - ((p : ℝ) + q + 1) / 2 :=
  unitaryDatum_siteContent_block d hd (d.bottomBlock i) _ (unitaryDatum_bottomSite_mem_block d hd i)

end ClassicalFPP.SectionFour
