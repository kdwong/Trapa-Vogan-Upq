import Upq.Aq.PositiveCharacters
import Upq.Aq.ResidualBlocks

/-! # The ordinary Langlands parameter and the two multisets -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n : ℕ} {d e : UnitaryBlockDatum p q}

/-- Equality of the positive characters up to permutation and of the
lowest compact types of the remaining real-infinitesimal-character
tempered factors. The residual signatures must coincide. -/
def LanglandsEquivalent (d e : UnitaryBlockDatum p q) : Prop :=
  (∃ σ : PositiveSlot d ≃ PositiveSlot e, ∀ i, inducingCharacter d i =
    inducingCharacter e (σ i)) ∧
  ∃ r s, ∃ f g : UnitaryBlockDatum r s, Residual d f ∧ Residual e g ∧
    f.lowestWeight = g.lowestWeight

theorem langlands_iff (hd : d.IsValid) (he : e.IsValid) :
    LanglandsEquivalent d e ↔ (unordered d).positive = (unordered e).positive ∧
      (unordered d).tempered = (unordered e).tempered := by
  rw [LanglandsEquivalent,characters_iff]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · rintro ⟨r,s,f,g,hf,hg,heq⟩
    obtain rfl := Lowest.injective hf.1 hg.1 hf.zero hg.zero heq
    exact (hf.blocks hd).symm.trans (hg.blocks he)
  intro h
  obtain ⟨f,hf,hm,_,_,_⟩ := split_slots hd
  exact ⟨_,_,f,f,residual_of_eq hd hf hm,residual_of_eq he hf (hm.trans h),rfl⟩

theorem langlands_orientations (hd : d.IsValid) (he : e.IsValid) :
    LanglandsEquivalent d e ↔ Equivalent d e :=
  (langlands_iff hd he).trans (ordered_parameter_iff hd he).symm

end Upq.Aq.Blocks
end
