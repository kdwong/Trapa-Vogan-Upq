import Upq.ComplexCharacter
import Upq.Aq.TemperedDatum

/-! # The strictly positive one-dimensional inducing characters -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n : ℕ} {d e : UnitaryBlockDatum p q}

open Angular Pf

abbrev PositiveSlot (d : UnitaryBlockDatum p q) :=
  {i : PairedSlot d // 0 < (characterAt d i).2}

def inducingCharacter (d : UnitaryBlockDatum p q) (i : PositiveSlot d) : ℂˣ →ₜ* ℂ :=
  complexCharacter (characterAt d i.val)

theorem positive_slots (d : UnitaryBlockDatum p q) :
    enum (fun i : PositiveSlot d ↦ characterAt d i.val) = (unordered d).positive := by
  let f := fun i : PairedSlot d ↦ 0 < (characterAt d i).2
  rw [positive_eq,← paired_slots,enum,enum,Multiset.filter_map,← filter_val]
  change _ = (univ.filter f).val.map (characterAt d)
  rw [← univ_val_map_subtype_val f,Multiset.map_map]
  rfl

theorem characters_iff :
    (∃ σ : PositiveSlot d ≃ PositiveSlot e, ∀ i, inducingCharacter d i =
        inducingCharacter e (σ i)) ↔ (unordered d).positive = (unordered e).positive := by
  rw [← positive_slots,← positive_slots]
  constructor
  · rintro ⟨σ,h⟩
    have he : (fun i : PositiveSlot d ↦ characterAt d i.val) =
        (fun i : PositiveSlot e ↦ characterAt e i.val) ∘ σ :=
      funext fun i ↦ complexCharacter_injective (h i)
    rw [he,enum_comp]
  intro h
  obtain ⟨σ,hs⟩ := enum_equiv h.symm
  exact ⟨σ,fun i ↦ congrArg complexCharacter (congrFun hs i)⟩

end Upq.Aq.Blocks
end
