import ClassicalFPP.SectionSixOriginalContents
import ClassicalFPP.SectionFiveResidual

/-! The original positive retained sites and their positions in the first
orthogonal zero string. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

abbrev positiveIndex {q s v : ℕ} (hs : s ≤ q) (hv : v ≤ s) := SectionFive.positiveIndex hs hv

def positiveSites {q s v : ℕ} (β : Weight q) (δ : ℕ) (hs : s ≤ q) (hv : v ≤ s) : Multiset ℕ :=
  Finset.univ.val.map (fun i ↦ site β δ (positiveIndex hs hv i))

theorem tailWeight_tail {q s v : ℕ} (β : Weight q) (hs : s ≤ q) (hv : v ≤ s) :
    tailWeight (tailWeight β hs) hv = tailWeight β (hv.trans hs) := by
  funext i
  change β _ = β _
  congr 1
  apply Fin.ext
  dsimp [tailIndex, SectionFive.tailIndex]
  omega

private theorem positiveSites_eq_prefix {q s v δ : ℕ} (β : Weight q)
    (hs : s ≤ q) (hv : v ≤ s) :
    prefixSites (tailWeight β hs) δ v = positiveSites β δ hs hv := by
  let f := fun i : Fin (s - v) ↦ site β δ (positiveIndex hs hv i)
  have he : prefixSites (tailWeight β hs) δ v = Finset.univ.val.map (f ∘ Fin.revPerm) := by
    unfold prefixSites SectionFour.segmentMultiset
    apply congrArg (Multiset.map · Finset.univ.val)
    funext i
    have hi := i.isLt
    simp only [Nat.zero_add]
    change site (tailWeight β hs) δ ⟨i.val, by omega⟩ = f (Fin.revPerm i)
    rw [tailWeight_site]
    dsimp only [f]
    congr 1
    apply Fin.ext
    simp only [tailIndex, SectionFive.tailIndex, positiveIndex, SectionFive.positiveIndex,
      Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  rfl

theorem rowSites_positive_split {q s v δ : ℕ} (β : Weight q) (hs : s ≤ q) (hv : v ≤ s) :
    rowSites β δ = prefixSites β δ s + positiveSites β δ hs hv +
      rowSites (tailWeight β (hv.trans hs)) δ := by
  rw [rowSites_split β hs, rowSites_split (tailWeight β hs) hv,
    tailWeight_tail, positiveSites_eq_prefix, add_assoc]

theorem original_second_row_split {q s v δ : ℕ} {β : Weight q} (hβ : Antitone β)
    (hs : s ≤ q) (hv : v ≤ s) (hz : v = zeroLength β) :
    rowSites β δ = prefixSites β δ s + positiveSites β δ hs hv + zeroSites v δ := by
  have hzero : tailWeight β (hv.trans hs) = 0 := by
    funext i
    apply (SectionFive.zero_iff_tail hβ _).mpr
    change q - zeroLength β ≤ q - v + i.val
    omega
  rw [rowSites_positive_split β hs hv, hzero, zero_rowSites]

theorem positiveIndex_site {q s v δ : ℕ} (β : Weight q) (hs : s ≤ q) (hv : v ≤ s)
    (i : Fin (s - v)) :
    site β δ (positiveIndex hs hv i) = β (positiveIndex hs hv i) + 2 * (v + i.val) + δ := by
  have := i.isLt
  dsimp [site, positiveIndex, SectionFive.positiveIndex]
  omega

theorem positive_coordinate {q s v : ℕ} {β : Weight q} (hβ : Antitone β)
    (hs : s ≤ q) (hv : v ≤ s) (hz : v = zeroLength β) (i : Fin (s - v)) :
    1 ≤ β (positiveIndex hs hv i) := by
  by_contra hn
  have he : β (positiveIndex hs hv i) = 0 := by omega
  have ht := (SectionFive.zero_iff_tail hβ _).mp he
  change q - zeroLength β ≤ q - v - (i.val + 1) at ht
  have hi := i.isLt
  omega

def pairPosition {q s v : ℕ} (β : Weight q) (hs : s ≤ q) (hv : v ≤ s)
    (σ : ℕ) (i : Fin (s - v)) : ℕ := i.val + 1 + (β (positiveIndex hs hv i) - σ) / 2

def pairParity {q s v : ℕ} (β : Weight q) (hs : s ≤ q) (hv : v ≤ s)
    (σ : ℕ) (i : Fin (s - v)) : ℕ := (β (positiveIndex hs hv i) - σ) % 2

theorem pairPosition_strictMono {q s v : ℕ} {β : Weight q} (hβ : Antitone β)
    (hs : s ≤ q) (hv : v ≤ s) (σ : ℕ) : StrictMono (pairPosition β hs hv σ) := by
  intro i j hij
  have hk : β (positiveIndex hs hv i) ≤ β (positiveIndex hs hv j) := hβ (by
    change q - v - (j.val + 1) ≤ q - v - (i.val + 1)
    have := hij
    omega)
  have hd : (β (positiveIndex hs hv i) - σ) / 2 ≤ (β (positiveIndex hs hv j) - σ) / 2 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hk σ)
  have hij' : i.val < j.val := hij
  dsimp [pairPosition]
  omega

theorem pairPosition_pos {q s v : ℕ} (β : Weight q) (hs : s ≤ q) (hv : v ≤ s)
    (σ : ℕ) (i : Fin (s - v)) : 1 ≤ pairPosition β hs hv σ i := by
  dsimp [pairPosition]
  omega

theorem original_pair_parameters {q s v ε δ : ℕ} {β : Weight q} (hβ : Antitone β)
    (hs : s ≤ q) (hv : v ≤ s) (hz : v = zeroLength β) (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    let σ := (ε - δ) + (δ - ε)
    (∀ i, pairParity β hs hv σ i ≤ 1) ∧
      (∀ i, site β δ (positiveIndex hs hv i) =
        2 * (v + (δ - ε) + pairPosition β hs hv σ i - 1) + ε + pairParity β hs hv σ i) ∧
      ∀ i, β (positiveIndex hs hv i) =
        2 * (pairPosition β hs hv σ i - (i.val + 1)) + σ + pairParity β hs hv σ i := by
  intro σ
  have hσ : σ ≤ 1 := by dsimp [σ]; omega
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := Nat.mod_lt (β (positiveIndex hs hv i) - σ) (by decide : 0 < 2)
    dsimp [pairParity]
    omega
  · have hk := positive_coordinate hβ hs hv hz i
    have hsite := positiveIndex_site (δ := δ) β hs hv i
    have he := Nat.mod_add_div (β (positiveIndex hs hv i) - σ) 2
    dsimp only [pairPosition, pairParity]
    dsimp [σ] at *
    omega
  · have hk := positive_coordinate hβ hs hv hz i
    have he := Nat.mod_add_div (β (positiveIndex hs hv i) - σ) 2
    dsimp only [pairPosition, pairParity]
    omega

/-- All paired positions and their two sites are determined by the
original dominant rows and the canonical cutoff. -/
theorem original_pair_position_bounds {q u ε δ : ℕ} {β : Weight q} (hβ : Antitone β)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hdim : 2 * zeroLength β + δ ≤ 2 * u + ε) :
    let v := zeroLength β
    let s := retainedRank β u ε δ
    let hs := (retainedRank_bounds hβ hdim).2.2
    let hv := (retainedRank_bounds hβ hdim).1
    let σ := (ε - δ) + (δ - ε)
    let r := pairPosition β hs hv σ
    StrictMono r ∧ ∀ i, 1 ≤ r i ∧ r i ≤ u - v - (δ - ε) := by
  intro v s hs hv σ r
  refine ⟨pairPosition_strictMono hβ hs hv σ, fun i ↦ ⟨pairPosition_pos β hs hv σ i, ?_⟩⟩
  have hp := (original_pair_parameters hβ hs hv rfl hε hδ).2.1 i
  have hr := pairPosition_pos β hs hv σ i
  have hcut := (retained_iff_tail hβ (positiveIndex hs hv i)).mpr (show
      q - s ≤ (positiveIndex hs hv i).val from by
    have := i.isLt
    dsimp [positiveIndex, SectionFive.positiveIndex]
    omega)
  have hfirst : v + (δ - ε) ≤ u := by dsimp [v]; omega
  change site β δ (positiveIndex hs hv i) =
    2 * (v + (δ - ε) + r i - 1) + ε + pairParity β hs hv σ i at hp
  omega

/-- In the one-based indexing of Lemma 6.3, the paired position satisfies
`i ≤ tᵢ ≤ i+m`, where `m` is the length of the unmatched string. -/
theorem original_pair_offset_bounds {q u ε δ : ℕ} {β : Weight q} (hβ : Antitone β)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hdim : 2 * zeroLength β + δ ≤ 2 * u + ε) :
    let v := zeroLength β
    let s := retainedRank β u ε δ
    let hs := (retainedRank_bounds hβ hdim).2.2
    let hv := (retainedRank_bounds hβ hdim).1
    let σ := (ε - δ) + (δ - ε)
    let m := u - s - (δ - ε)
    ∀ i, i.val + 1 ≤ pairPosition β hs hv σ i ∧
      pairPosition β hs hv σ i ≤ i.val + 1 + m := by
  intro v s hs hv σ m i
  have hi := i.isLt
  let j : Fin s := ⟨s - v - (i.val + 1), by omega⟩
  have he : tailWeight β hs j = β (positiveIndex hs hv i) := by
    change β _ = β _
    congr 1
    apply Fin.ext
    dsimp [tailIndex, SectionFive.tailIndex, positiveIndex, SectionFive.positiveIndex, j]
    omega
  have hk := (retained_weight_bound hβ hdim).2 j
  rw [he] at hk
  have hd := (residual_dimension hε hδ (retainedRank_bounds hβ hdim).2.1).1
  change 2 * u + ε - (2 * s + δ) = 2 * m + σ at hd
  have hp := (original_pair_parameters hβ hs hv rfl hε hδ).2.2 i
  change β (positiveIndex hs hv i) =
    2 * (pairPosition β hs hv σ i - (i.val + 1)) + σ + pairParity β hs hv σ i at hp
  have hlo : i.val + 1 ≤ pairPosition β hs hv σ i := by
    dsimp [pairPosition]
    omega
  exact ⟨hlo, by omega⟩

end ClassicalFPP.SectionSix
