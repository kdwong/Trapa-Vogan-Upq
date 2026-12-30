import ClassicalFPP.SectionSixResidual
import ClassicalFPP.SectionFourPlateauDecomposition

/-! The residual compact row and the original two-row site decomposition. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

/-- The number of compact coordinates at least two. -/
def planeRank {n : ℕ} (lam : Weight n) : ℕ :=
  n - (Finset.univ.filter fun i ↦ lam i < 2).card

/-- The number of compact coordinates equal to one. -/
def oddLineCount {n : ℕ} (lam : Weight n) : ℕ :=
  (Finset.univ.filter fun i ↦ lam i < 2).card - zeroLength lam

/-- A dominant nonnegative row has exactly the form
`(l₁,…,lᵣ,1ʲ,0ᵛ)`, with the positions and the three lengths determined by
the original row. -/
theorem residual_row_shape {n : ℕ} {lam : Weight n} (hlam : Antitone lam) :
    planeRank lam + oddLineCount lam + zeroLength lam = n ∧
      (∀ i, i.val < planeRank lam → 2 ≤ lam i) ∧
      (∀ i, planeRank lam ≤ i.val → i.val < planeRank lam + oddLineCount lam → lam i = 1) ∧
      ∀ i, planeRank lam + oddLineCount lam ≤ i.val → lam i = 0 := by
  have hc : (Finset.univ.filter fun i ↦ lam i < 2).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hv : zeroLength lam ≤ (Finset.univ.filter fun i ↦ lam i < 2).card := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hi).2
      omega⟩
  have hlen : planeRank lam + oddLineCount lam + zeroLength lam = n := by
    dsimp [planeRank, oddLineCount]
    omega
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro i hi
    have h := SectionFour.lowerLevel_card_iff lam hlam 2 i
    change lam i < 2 ↔ planeRank lam ≤ i.val at h
    omega
  · intro i hi hj
    have h := (SectionFour.lowerLevel_card_iff lam hlam 2 i).mpr hi
    have hz := SectionFive.zero_iff_tail hlam i
    change lam i = 0 ↔ n - zeroLength lam ≤ i.val at hz
    omega
  · intro i hi
    apply (SectionFive.zero_iff_tail hlam i).mpr
    change n - zeroLength lam ≤ i.val
    omega

def prefixSites {n : ℕ} (α : Weight n) (ε s : ℕ) : Multiset ℕ :=
  SectionFour.segmentMultiset (site α ε) 0 (n - s) (by omega)

theorem rowSites_split {n s ε : ℕ} (α : Weight n) (hs : s ≤ n) :
    rowSites α ε = prefixSites α ε s + rowSites (tailWeight α hs) ε := by
  have h := SectionFour.segmentMultiset_prefix_split (site α ε) (n - s) (Nat.sub_le n s)
  simp only [Nat.sub_sub_self hs] at h
  change rowSites α ε = prefixSites α ε s + _ at h
  rw [h]
  congr 1
  apply congrArg (Multiset.map · Finset.univ.val)
  funext i
  exact (tailWeight_site α hs i).symm

/-- Both residual compact rows occur with precisely their original sites.
The large residual compact row is zero. -/
theorem original_residual_sites {p q ε δ : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε) :
    let u := zeroLength α
    let s := retainedRank β u ε δ
    let hs := (retainedRank_bounds hβ hdim).2.2
    sites α β ε δ = (prefixSites α ε u + prefixSites β δ s) +
      (rowSites (0 : Weight u) ε + rowSites (tailWeight β hs) δ) := by
  intro u s hs
  have hz : tailWeight α (SectionFive.zeroLength_le α) = 0 := SectionFive.zero_tailWeight hα
  rw [sites, rowSites_split α (SectionFive.zeroLength_le α),
    rowSites_split β hs, hz]
  ac_rfl

theorem prefix_zero_tail_lower {p ε B : ℕ} {α : Weight p}
    (hα : Antitone α) (hB : B ∈ prefixSites α ε (zeroLength α)) :
    2 * zeroLength α + ε + 1 ≤ B := by
  unfold prefixSites SectionFour.segmentMultiset at hB
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hB
  let j : Fin p := i.castLE (Nat.sub_le p (zeroLength α))
  have hz := SectionFive.zero_iff_tail hα j
  change α j = 0 ↔ p - zeroLength α ≤ i.val at hz
  have hip := i.isLt
  have he : site α ε j = B := by simpa only [j, Fin.castLE, Nat.zero_add] using hi
  have hpos : 1 ≤ α j := by omega
  dsimp only [site] at he
  change α j + 2 * (p - (i.val + 1)) + ε = B at he
  omega

theorem prefix_retained_lower {q u ε δ B : ℕ} {β : Weight q} (hβ : Antitone β)
    (hB : B ∈ prefixSites β δ (retainedRank β u ε δ)) : 2 * u + ε ≤ B := by
  unfold prefixSites SectionFour.segmentMultiset at hB
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hB
  let j : Fin q := i.castLE (Nat.sub_le q (retainedRank β u ε δ))
  have ht := retained_iff_tail (u := u) (ε := ε) (δ := δ) hβ j
  have hip := i.isLt
  have he : site β δ j = B := by simpa only [j, Fin.castLE, Nat.zero_add] using hi
  change site β δ j < 2 * u + ε ↔ q - retainedRank β u ε δ ≤ i.val at ht
  omega

end ClassicalFPP.SectionSix
