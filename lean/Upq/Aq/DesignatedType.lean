import Upq.Aq.BlockWitness

/-! # The constituent with a prescribed lowest compact type -/

noncomputable section
open ClassicalFPP
namespace Upq.Aq.Blocks
variable {p q : ℕ} {D : Blocks} {G : UnitaryPair p q} {X : Representations.{0} G.pair}

/-- The constituent in Method I, with the specified lowest compact type. -/
def Designated (d : UnitaryBlockDatum p q) (G : UnitaryPair p q)
    (X : Representations.{0} G.pair) : Prop :=
  ∃ h : d.IsValid, G.Lowest X ⟨d.lowestWeight,h.2.2.2.2.2.2⟩ ∧
    G.coords.InInducedSeries d X

theorem labels_iff : D.Labels G X ↔
    ∃ d : UnitaryBlockDatum p q, Designated d G X ∧ unordered d = D := by
  constructor
  · rintro ⟨_,d,hd,h,⟨μ,he,hl⟩,hx⟩
    have e : μ = ⟨d.lowestWeight,hd.2.2.2.2.2.2⟩ := Subtype.ext he
    exact ⟨d,⟨hd,e ▸ hl,hx⟩,h⟩
  rintro ⟨d,⟨hd,hl,hx⟩,rfl⟩
  exact ⟨valid hd,d,hd,rfl,⟨_,rfl,hl⟩,hx⟩

end Upq.Aq.Blocks
end
