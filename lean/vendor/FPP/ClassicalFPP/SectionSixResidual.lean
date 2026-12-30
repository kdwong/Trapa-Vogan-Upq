import ClassicalFPP.SectionSixTransfer
import ClassicalFPP.SectionFiveSites

/-! The original residual cutoff and dimension and weight bounds of Lemma 6.3. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionSix

abbrev zeroLength {n : ℕ} (α : Weight n) := SectionFive.zeroLength α
abbrev tailIndex {n s : ℕ} (hs : s ≤ n) := SectionFive.tailIndex hs
abbrev tailWeight {n s : ℕ} (α : Weight n) (hs : s ≤ n) := SectionFive.tailWeight α hs

/-- The number of second-row sites strictly below `2u+ε`. -/
def retainedRank {q : ℕ} (β : Weight q) (u ε δ : ℕ) : ℕ :=
  (Finset.univ.filter fun i ↦ site β δ i < 2 * u + ε).card

theorem retained_iff_tail {q u ε δ : ℕ} {β : Weight q}
    (hβ : Antitone β) (i : Fin q) :
    site β δ i < 2 * u + ε ↔ q - retainedRank β u ε δ ≤ i.val := by
  apply SectionFour.lowerLevel_card_iff (site β δ) ?_ (2 * u + ε) i
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · rfl
  · have := site_spacing (ε := δ) hβ h; omega

theorem retainedRank_bounds {q u ε δ : ℕ} {β : Weight q} (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * u + ε) :
    zeroLength β ≤ retainedRank β u ε δ ∧
      2 * retainedRank β u ε δ + δ ≤ 2 * u + ε ∧ retainedRank β u ε δ ≤ q := by
  have hs : retainedRank β u ε δ ≤ q :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  refine ⟨Finset.card_le_card ?_, ?_, hs⟩
  · intro i hi
    have hz : β i = 0 := by have := (Finset.mem_filter.mp hi).2; omega
    have ht := (SectionFive.zero_iff_tail hβ i).mp hz
    change q - zeroLength β ≤ i.val at ht
    have hv : zeroLength β ≤ q := SectionFive.zeroLength_le β
    have := i.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [site]; omega⟩
  · by_cases hv : retainedRank β u ε δ ≤ zeroLength β
    · omega
    let i : Fin q := ⟨q - retainedRank β u ε δ, by omega⟩
    have h := (retained_iff_tail hβ i).mpr le_rfl
    have hp : 1 ≤ β i := by
      by_contra hn
      have hz : β i = 0 := by omega
      have ht := (SectionFive.zero_iff_tail hβ i).mp hz
      change q - zeroLength β ≤ q - retainedRank β u ε δ at ht
      have hv : zeroLength β ≤ q := SectionFive.zeroLength_le β
      omega
    have hi : site β δ i = β i + 2 * (retainedRank β u ε δ - 1) + δ := by
      have hv : 0 < retainedRank β u ε δ := by omega
      dsimp [site, i]
      omega
    rw [hi] at h
    omega

theorem tailWeight_site {n s ε : ℕ} (α : Weight n) (hs : s ≤ n) (i : Fin s) :
    site (tailWeight α hs) ε i = site α ε (tailIndex hs i) := by
  have := i.isLt
  dsimp [site, tailWeight, tailIndex, SectionFive.tailWeight, SectionFive.tailIndex]
  omega

/-- The retained compact row is dominant and bounded by `d+1`, directly
from the original site cutoff. -/
theorem retained_weight_bound {q u ε δ : ℕ} {β : Weight q} (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * u + ε) :
    let s := retainedRank β u ε δ
    let hs := (retainedRank_bounds hβ hdim).2.2
    let d := 2 * u + ε - (2 * s + δ)
    Antitone (tailWeight β hs) ∧ ∀ i, tailWeight β hs i ≤ d + 1 := by
  intro s hs d
  refine ⟨SectionFive.tailWeight_antitone hβ hs, fun i ↦ ?_⟩
  let j : Fin q := ⟨q - s, by have := i.isLt; omega⟩
  have h := (retained_iff_tail hβ j).mpr le_rfl
  have hdim' := (retainedRank_bounds hβ hdim).2.1
  have hle : tailWeight β hs i ≤ β j := hβ (by
    change q - s ≤ q - s + i.val
    omega)
  have hj : site β δ j = β j + 2 * (s - 1) + δ := by
    have hv : 0 < s := by have := i.isLt; omega
    dsimp [site, j]
    omega
  rw [hj] at h
  dsimp [d]
  omega

/-- The parity of the residual dimension difference and the length of its
unmatched compact string, including mixed parity. -/
theorem residual_dimension {u s ε δ : ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hdim : 2 * s + δ ≤ 2 * u + ε) :
    let σ := (ε - δ) + (δ - ε)
    let m := u - s - (δ - ε)
    2 * u + ε - (2 * s + δ) = 2 * m + σ ∧ σ ≤ 1 := by
  dsimp
  omega

/-- The compact coordinates of the unmatched trivial orthogonal factor. -/
def fixedCoordinate (σ : ℕ) (i : ℕ) : ℝ := (σ : ℝ) / 2 + i

theorem fixed_string_last (m σ : ℕ) :
    fixedCoordinate σ m = ((2 * (m + 1) + σ : ℕ) : ℝ) / 2 - 1 := by
  dsimp [fixedCoordinate]
  push_cast
  ring

/-- The elementary dimension identities for the plane and real-line factors. -/
theorem residual_line_count {s r j v δ : ℕ} (hs : s = v + r + j) :
    2 * s + δ - 2 * r = 2 * (v + j) + δ ∧ 2 * j ≤ 2 * s + δ - 2 * r := by
  omega

theorem paired_degree_bounds {u s ε δ i t e k : ℕ}
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hdim : 2 * s + δ ≤ 2 * u + ε)
    (ht₀ : i ≤ t) (ht₁ : t ≤ i + (u - s - (δ - ε))) (he : e ≤ 1)
    (hk : k = 2 * (t - i) + ((ε - δ) + (δ - ε)) + e) (hk₀ : 1 ≤ k) :
    1 ≤ k ∧ k ≤ (2 * u + ε - (2 * s + δ)) + 1 := by
  have := residual_dimension hε hδ hdim
  dsimp at this
  constructor
  · exact hk₀
  · omega

end ClassicalFPP.SectionSix
