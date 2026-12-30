import ClassicalFPP.SectionFourUnfolding
import ClassicalFPP.SectionFourCentral
import ClassicalFPP.UnitaryBlockData
import Mathlib.Data.Fin.Rev

/-! The folded unitary weight, its two directional changes, and the
ambient horizontal strips of Lemma 4.2. -/

noncomputable section

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

def positiveSiteCount {n : ℕ} (μ : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun a ↦ 0 < site μ a)).card

theorem shiftedSites_antitone {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) : Antitone (site μ) := by
  intro a b hab
  have hm := hμ hab
  have hv : a.val ≤ b.val := hab
  dsimp only [site]
  omega

theorem positiveSiteCount_cut {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (a : Fin n) :
    0 < site μ a ↔ a.val < positiveSiteCount μ :=
  upperLevel_card_iff (site μ) (shiftedSites_antitone μ hμ) 0 a

theorem positiveSiteCount_le {n : ℕ} (μ : Fin n → ℤ) : positiveSiteCount μ ≤ n := by
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

def foldedTopIndex {d : ℕ} (e : ℕ) (i : Fin d) : Fin (d + e) := Fin.castAdd e i

def foldedBottomIndex (d : ℕ) {e : ℕ} (j : Fin e) : Fin (d + e) := Fin.natAdd d j.rev

def foldedUnitaryWeight {d e : ℕ} (μ : Fin (d + e) → ℤ) : UnitaryWeight d e :=
  ⟨fun i ↦ (μ (foldedTopIndex e i) : ℝ) + e,
   fun j ↦ -(μ (foldedBottomIndex d j) : ℝ) + d⟩

theorem folded_indices_lt {d e : ℕ} (i : Fin d) (j : Fin e) :
    foldedTopIndex e i < foldedBottomIndex d j := by
  change i.val < d + j.rev.val
  have := i.isLt
  omega

@[simp] theorem foldedTopIndex_inj {d e : ℕ} (i j : Fin d) :
    foldedTopIndex e i = foldedTopIndex e j ↔ i = j := by
  exact Fin.castAdd_inj

@[simp] theorem foldedBottomIndex_inj {d e : ℕ} (i j : Fin e) :
    foldedBottomIndex d i = foldedBottomIndex d j ↔ i = j := by
  constructor
  · intro h
    apply Fin.rev_injective
    apply Fin.ext
    have hv := congrArg Fin.val h
    change d + i.rev.val = d + j.rev.val at hv
    omega
  · rintro rfl
    rfl

@[simp] theorem foldedTopIndex_ne_bottom {d e : ℕ} (i : Fin d) (j : Fin e) :
    foldedTopIndex e i ≠ foldedBottomIndex d j := (folded_indices_lt i j).ne

@[simp] theorem foldedBottomIndex_ne_top {d e : ℕ} (i : Fin d) (j : Fin e) :
    foldedBottomIndex d j ≠ foldedTopIndex e i := (folded_indices_lt i j).ne.symm

private theorem unitaryWeight_ext {d e : ℕ} {α β : UnitaryWeight d e}
    (ht : α.top = β.top) (hb : α.bottom = β.bottom) : α = β := by
  cases α
  cases β
  congr 1 <;> assumption

theorem folded_raisedPair {d e : ℕ} (μ : Fin (d + e) → ℤ) (i : Fin d) (j : Fin e) :
    foldedUnitaryWeight (raisedPair μ (foldedTopIndex e i) (foldedBottomIndex d j)) =
      (foldedUnitaryWeight μ).shift .plus i j := by
  apply unitaryWeight_ext
  · funext a
    by_cases ha : a = i
    all_goals simp [foldedUnitaryWeight, UnitaryWeight.shift, raisedPair, ha] <;> ring
  · funext b
    by_cases hb : b = j
    all_goals simp [foldedUnitaryWeight, UnitaryWeight.shift, raisedPair, hb] <;> ring

theorem folded_loweredPair {d e : ℕ} (μ : Fin (d + e) → ℤ) (i : Fin d) (j : Fin e) :
    foldedUnitaryWeight (loweredPair μ (foldedTopIndex e i) (foldedBottomIndex d j)) =
      (foldedUnitaryWeight μ).shift .minus i j := by
  apply unitaryWeight_ext
  · funext a
    by_cases ha : a = i
    all_goals simp [foldedUnitaryWeight, UnitaryWeight.shift, loweredPair, ha] <;> ring
  · funext b
    by_cases hb : b = j
    all_goals simp [foldedUnitaryWeight, UnitaryWeight.shift, loweredPair, hb] <;> ring

/-- The integer `d` is the actual cut between positive and nonpositive
sites. Dominance of the folded weight is exactly the needed row inequality. -/
theorem folded_dominance_gives_outer_rows {d e : ℕ} (μ ν : Fin (d + e) → ℤ)
    (hcut : ∀ a, 0 < site μ a ↔ a.val < d)
    (hν : (foldedUnitaryWeight ν).IsDominantIntegral) : IsFoldedRowDominant μ ν := by
  constructor
  · intro a ha b hb hab
    let ia : Fin d := ⟨a.val, (hcut a).mp ha⟩
    let ib : Fin d := ⟨b.val, (hcut b).mp hb⟩
    have hia : foldedTopIndex e ia = a := Fin.ext rfl
    have hib : foldedTopIndex e ib = b := Fin.ext rfl
    have ht := hν.1 (show ia ≤ ib from hab)
    change (ν (foldedTopIndex e ib) : ℝ) + e ≤ (ν (foldedTopIndex e ia) : ℝ) + e at ht
    rw [hia, hib] at ht
    exact_mod_cast (by linarith : (ν b : ℝ) ≤ ν a)
  · intro a ha b hb hab
    change site μ a ≤ 0 at ha
    change site μ b ≤ 0 at hb
    have hda : d ≤ a.val := by
      by_contra h
      have hp := (hcut a).mpr (lt_of_not_ge h)
      omega
    have hdb : d ≤ b.val := by
      by_contra h
      have hp := (hcut b).mpr (lt_of_not_ge h)
      omega
    let ia : Fin e := ⟨a.val - d, by have := a.isLt; omega⟩
    let ib : Fin e := ⟨b.val - d, by have := b.isLt; omega⟩
    have hia : foldedBottomIndex d ia.rev = a := by
      change Fin.natAdd d ia.rev.rev = a
      rw [Fin.rev_rev]
      apply Fin.ext
      change d + (a.val - d) = a.val
      omega
    have hib : foldedBottomIndex d ib.rev = b := by
      change Fin.natAdd d ib.rev.rev = b
      rw [Fin.rev_rev]
      apply Fin.ext
      change d + (b.val - d) = b.val
      omega
    have horder : ib.rev ≤ ia.rev := by
      apply Fin.rev_le_rev.mpr
      change a.val - d ≤ b.val - d
      exact Nat.sub_le_sub_right hab d
    have ht := hν.2.1 horder
    change -(ν (foldedBottomIndex d ia.rev) : ℝ) + d ≤
      -(ν (foldedBottomIndex d ib.rev) : ℝ) + d at ht
    rw [hia, hib] at ht
    exact_mod_cast (by linarith : (ν b : ℝ) ≤ ν a)

theorem folded_plus_horizontal_strip {d e : ℕ} (μ : Fin (d + e) → ℤ)
    (hμ : Antitone μ) (hcount : positiveSiteCount μ = d)
    (i : Fin d) (j : Fin e)
    (hp : 0 < signedContent μ (foldedTopIndex e i))
    (hn : signedContent μ (foldedBottomIndex d j) < 0)
    (houter : ((foldedUnitaryWeight μ).shift .plus i j).IsDominantIntegral) :
    IsHorizontalTwoStrip μ (raisedPair μ (foldedTopIndex e i) (foldedBottomIndex d j)) := by
  have hd : (foldedUnitaryWeight
      (raisedPair μ (foldedTopIndex e i) (foldedBottomIndex d j))).IsDominantIntegral := by
    rw [folded_raisedPair]
    exact houter
  have hcut (a : Fin (d + e)) : 0 < site μ a ↔ a.val < d := by
    simpa only [hcount] using positiveSiteCount_cut μ hμ a
  exact raisedPair_horizontal_all_ranks μ hμ _ _ (folded_indices_lt i j) hp hn
    (folded_dominance_gives_outer_rows μ _ hcut hd)

theorem folded_minus_horizontal_strip {d e : ℕ} (μ : Fin (d + e) → ℤ)
    (hμ : Antitone μ) (hcount : positiveSiteCount μ = d)
    (i : Fin d) (j : Fin e)
    (hp : 0 < signedContent μ (foldedTopIndex e i))
    (hn : signedContent μ (foldedBottomIndex d j) < 0)
    (houter : ((foldedUnitaryWeight μ).shift .minus i j).IsDominantIntegral) :
    IsHorizontalTwoStrip (loweredPair μ (foldedTopIndex e i) (foldedBottomIndex d j)) μ := by
  have hd : (foldedUnitaryWeight
      (loweredPair μ (foldedTopIndex e i) (foldedBottomIndex d j))).IsDominantIntegral := by
    rw [folded_loweredPair]
    exact houter
  have hcut (a : Fin (d + e)) : 0 < site μ a ↔ a.val < d := by
    simpa only [hcount] using positiveSiteCount_cut μ hμ a
  exact loweredPair_horizontal_all_ranks μ hμ _ _ (folded_indices_lt i j) hp hn
    (folded_dominance_gives_outer_rows μ _ hcut hd)

end ClassicalFPP.SectionFour
