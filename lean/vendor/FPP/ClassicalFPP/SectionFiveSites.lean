import ClassicalFPP.SectionFiveResidual
import ClassicalFPP.SectionFourCentralCut

/-! The residual compact rows selected from the original weight in Proposition 5.2. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFive

/-- The number of zero coordinates in a nonnegative compact row. -/
def zeroLength {n : ℕ} (α : Weight n) : ℕ := (Finset.univ.filter fun i ↦ α i < 1).card

/-- The second-row sites retained by the original cutoff `2a+1`. -/
def retainedRank {q : ℕ} (β : Weight q) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun i ↦ site β i < 2 * a + 2).card

theorem zeroLength_le {n : ℕ} (α : Weight n) : zeroLength α ≤ n := by
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem zero_iff_tail {n : ℕ} {α : Weight n} (hα : Antitone α) (i : Fin n) :
    α i = 0 ↔ n - zeroLength α ≤ i.val := by
  simpa only [zeroLength, Nat.lt_one_iff] using SectionFour.lowerLevel_card_iff α hα 1 i

theorem retained_iff_tail {q : ℕ} {β : Weight q} (hβ : Antitone β) (a : ℕ) (i : Fin q) :
    site β i < 2 * a + 2 ↔ q - retainedRank β a ≤ i.val := by
  apply SectionFour.lowerLevel_card_iff (site β) ?_ (2 * a + 2) i
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · rfl
  · have := site_spacing hβ h; omega

/-- Both zero tails are retained, and the retained small row is no longer
than the large zero tail. Thus `s=b+R≤a` and `m=a-s≥0`. -/
theorem retainedRank_bounds {q : ℕ} {β : Weight q} (hβ : Antitone β) {a : ℕ}
    (hab : zeroLength β ≤ a) :
    zeroLength β ≤ retainedRank β a ∧ retainedRank β a ≤ a ∧ retainedRank β a ≤ q := by
  have hs : retainedRank β a ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  refine ⟨Finset.card_le_card ?_, ?_, hs⟩
  · intro i hi
    have hz : β i = 0 := by have := (Finset.mem_filter.mp hi).2; omega
    have ht := (zero_iff_tail hβ i).mp hz
    have := i.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [site]; omega⟩
  · by_cases hzero : retainedRank β a = 0
    · omega
    let i : Fin q := ⟨q - retainedRank β a, by omega⟩
    have h := (retained_iff_tail hβ a i).mpr le_rfl
    dsimp [site, i] at h
    omega

/-- The original index of a coordinate in a terminal subrow. -/
def tailIndex {n s : ℕ} (hs : s ≤ n) (i : Fin s) : Fin n :=
  ⟨n - s + i.val, by have := i.isLt; omega⟩

def tailWeight {n s : ℕ} (α : Weight n) (hs : s ≤ n) : Weight s := fun i ↦ α (tailIndex hs i)

theorem tailWeight_antitone {n s : ℕ} {α : Weight n} (hα : Antitone α) (hs : s ≤ n) :
    Antitone (tailWeight α hs) := by
  intro i j hij
  apply hα
  change n - s + i.val ≤ n - s + j.val
  exact Nat.add_le_add_left hij _

/-- The residual compact rows preserve the original shifted sites exactly. -/
theorem tailWeight_site {n s : ℕ} (α : Weight n) (hs : s ≤ n) (i : Fin s) :
    site (tailWeight α hs) i = site α (tailIndex hs i) := by
  have := i.isLt
  dsimp [site, tailWeight, tailIndex]
  omega

theorem zero_tailWeight {n : ℕ} {α : Weight n} (hα : Antitone α) :
    tailWeight α (zeroLength_le α) = 0 := by
  funext i
  apply (zero_iff_tail hα _).mpr
  change n - zeroLength α ≤ n - zeroLength α + i.val
  omega

/-- The actual retained second row is dominant and every coordinate is
at most `2m+1`, where `m=a-s`. No site-profile hypothesis is needed. -/
theorem retained_weight_bound {q : ℕ} {β : Weight q} (hβ : Antitone β) {a : ℕ}
    (hab : zeroLength β ≤ a) :
    let s := retainedRank β a
    let hs := (retainedRank_bounds hβ hab).2.2
    Antitone (tailWeight β hs) ∧ ∀ i, tailWeight β hs i ≤ 2 * (a - s) + 1 := by
  intro s hs
  refine ⟨tailWeight_antitone hβ hs, fun i ↦ ?_⟩
  let j : Fin q := ⟨q - s, by have := i.isLt; omega⟩
  have h := (retained_iff_tail hβ a j).mpr le_rfl
  have hsa := (retainedRank_bounds hβ hab).2.1
  have hβi : tailWeight β hs i ≤ β j := hβ (by change q - s ≤ q - s + i.val; omega)
  change β j + 2 * (q - (q - s)) < 2 * a + 2 at h
  omega

/-- The positive retained coordinates, enumerated from the zero tail outwards. -/
def positiveIndex {q s b : ℕ} (hs : s ≤ q) (hb : b ≤ s) (i : Fin (s - b)) : Fin q :=
  ⟨q - b - (i.val + 1), by have := i.isLt; omega⟩

theorem positiveIndex_site {q s b : ℕ} (β : Weight q) (hs : s ≤ q) (hb : b ≤ s)
    (i : Fin (s - b)) :
    site β (positiveIndex hs hb i) = β (positiveIndex hs hb i) + 2 * (b + i.val + 1) := by
  have := i.isLt
  dsimp only [site, positiveIndex]
  omega

/-- The parity decomposition of an actual second-row site has compact
weight equal to the original compact coordinate. -/
theorem positive_site_parameters {q s b : ℕ} (β : Weight q) (hs : s ≤ q) (hb : b ≤ s) :
    let k := fun i ↦ β (positiveIndex hs hb i)
    let r := fun i ↦ i.val + 1 + k i / 2
    let e := fun i ↦ k i % 2
    (∀ i, site β (positiveIndex hs hb i) = 2 * b + 2 * r i + e i) ∧
      (∀ i, lineWeight r e i = k i) := by
  intro k r e
  constructor <;> intro i
  · have h := positiveIndex_site β hs hb i
    change site β (positiveIndex hs hb i) = k i + 2 * (b + i.val + 1) at h
    have hd := Nat.mod_add_div (k i) 2
    dsimp only [r, e]
    omega
  · have hd := Nat.mod_add_div (k i) 2
    dsimp only [lineWeight, r, e]
    omega

theorem positive_positions_strictMono {q s b : ℕ} {β : Weight q} (hβ : Antitone β)
    (hs : s ≤ q) (hb : b ≤ s) :
    StrictMono (fun i : Fin (s - b) ↦ i.val + 1 + β (positiveIndex hs hb i) / 2) := by
  intro i j hij
  have h : β (positiveIndex hs hb i) ≤ β (positiveIndex hs hb j) := hβ (by
    change q - b - (j.val + 1) ≤ q - b - (i.val + 1)
    have h : i.val < j.val := hij
    omega)
  have hd : β (positiveIndex hs hb i) / 2 ≤ β (positiveIndex hs hb j) / 2 :=
    Nat.div_le_div_right h
  have h : i.val < j.val := hij
  dsimp only
  omega

/-- For the original cutoff, the quaternionic compact line weights are
positive original coordinates and satisfy the full bound of Proposition 5.2. -/
theorem positive_coordinate_bounds {q s b a : ℕ} {β : Weight q} (hβ : Antitone β)
    (hs : s ≤ q) (hb : b ≤ s) (hz : b = zeroLength β) (hsa : s ≤ a)
    (hcut : ∀ j : Fin q, q - s ≤ j.val → site β j < 2 * a + 2) (i : Fin (s - b)) :
    1 ≤ β (positiveIndex hs hb i) ∧ β (positiveIndex hs hb i) ≤ 2 * (a - s) + 1 := by
  have hi := i.isLt
  have hpos : 1 ≤ β (positiveIndex hs hb i) := by
    by_contra h
    have hzero : β (positiveIndex hs hb i) = 0 := by omega
    have ht := (zero_iff_tail hβ _).mp hzero
    dsimp only [positiveIndex] at ht
    omega
  let j : Fin q := ⟨q - s, by omega⟩
  have h := hcut j le_rfl
  have hβi : β (positiveIndex hs hb i) ≤ β j := hβ (by
    change q - s ≤ q - b - (i.val + 1)
    omega)
  change β j + 2 * (q - (q - s)) < 2 * a + 2 at h
  exact ⟨hpos, by omega⟩

end ClassicalFPP.SectionFive
