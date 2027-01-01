import Upq.Aq.TemperedDatum

/-! # The zero exponents and the unpaired positions in the remaining unitary group -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n : ℕ} {d e : UnitaryBlockDatum p q}

def zeroPairs (b : UnitaryBlock) := #{i | b.exponent i = 0}

def stationary (b : UnitaryBlock) : UnitaryBlock :=
  ⟨b.topSize - b.bottomSize + zeroPairs b, b.bottomSize - b.topSize + zeroPairs b,
    b.twiceContent,b.shape,fun _ ↦ 0⟩

def survives (b : UnitaryBlock) : Prop := b.topSize ≠ b.bottomSize ∨ ∃ i, b.exponent i = 0

theorem count_pairs {b : UnitaryBlock} (hb : b.IsValid) :
    (expanding b).card + zeroPairs b = min b.topSize b.bottomSize := by
  let f := fun i ↦ 0 < b.exponent i
  have he : (fun i ↦ b.exponent i = 0) = (fun i ↦ ¬ f i) :=
    funext fun i ↦ propext ⟨fun h ↦ (le_of_eq h).not_gt,
      fun h ↦ le_antisymm (le_of_not_gt h) (hb.2.2.2 i)⟩
  simp only [zeroPairs,he,expanding,Multiset.card_map,Finset.card_val]
  exact (card_filter_add_card_filter_not (s := univ) f).trans (by simp)

theorem stationary_eq {b : UnitaryBlock} (hb : b.IsValid) : stationary b = remainder b := by
  have ht := count_pairs hb
  have h₁ : b.topSize - b.bottomSize + zeroPairs b = b.topSize - (expanding b).card := by omega
  have h₂ : b.bottomSize - b.topSize + zeroPairs b = b.bottomSize - (expanding b).card := by omega
  exact congrArg₂ (fun r s ↦ UnitaryBlock.mk r s b.twiceContent b.shape (fun _ ↦ 0)) h₁ h₂

theorem part_iff {b c : UnitaryBlock} (hb : b.IsValid) :
    c ∈ temperedPart b ↔ survives b ∧ c = stationary b := by
  have he : 0 < (stationary b).topSize + (stationary b).bottomSize ↔ survives b := by
    have hz : 0 < zeroPairs b ↔ ∃ i, b.exponent i = 0 := by
      simp [zeroPairs,card_pos,Finset.Nonempty]
    simp only [stationary,survives,← hz]
    omega
  rw [temperedPart,← stationary_eq hb]
  split <;> rename_i h
  · simp [he.mp h]
  simp [mt he.mpr h]

end Upq.Aq.Blocks
end
