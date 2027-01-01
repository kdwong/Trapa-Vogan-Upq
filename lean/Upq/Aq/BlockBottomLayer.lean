import Upq.Aq.BlockShifts

/-! # The inducing datum and its bottom layer on a consecutive factor -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n r s : ℕ} {d : UnitaryBlockDatum p q} {e : UnitaryBlockDatum r s}
  {J : Columns}

variable {t : Fin d.length → Fin J.length} {i : Fin J.length}

/-- On restriction to the factor, subtract the outer half-sum of roots
from the block contents. The two lowest weight rows are then related by
the sums of the outer noncompact roots, including all multiplicities. -/
def Bottom (d : UnitaryBlockDatum p q) (J : Columns) (t : Fin d.length → Fin J.length)
    (i : Fin J.length) (e : UnitaryBlockDatum r s) : Prop :=
  ∃ g : Fin e.length → Fin d.length, StrictMono g ∧
    (∀ k, (∃ j, g j = k) ↔ t k = i) ∧
    (∀ j, d.block (g j) = {e.block j with
        twiceContent := (e.block j).twiceContent + detWeight J i}) ∧
    (∃ u : Fin r ≃ {x // t (d.topBlock x) = i}, ∀ x,
      d.lowestWeight.top (u x).val = e.lowestWeight.top x + rowShift J true i) ∧
    (∃ v : Fin s ≃ {x // t (d.bottomBlock x) = i}, ∀ x,
      d.lowestWeight.bottom (v x).val = e.lowestWeight.bottom x + rowShift J false i)

theorem Inner.bottom (hd : d.IsValid) (he : e.IsValid)
    (ho : Antitone t) (hs : Sizes d J t) (H : Inner d t i e) : Bottom d J t i e := by
  obtain ⟨g,hg,hi,h⟩ := H
  have hb := fun j ↦ (h j).2
  have hl := fun j ↦ (h j).1
  have hθ (k) : (d.block (g k)).orientationOffset = (e.block k).orientationOffset := by
    rw [hb]; rfl
  have ht := Inner.shift ho hs hg hi hb
  have hr := hl
  simp only [UnitaryBlockDatum.leviContent] at hr
  refine ⟨g,hg,hi,?_,?_,?_⟩
  · intro j
    rw [← Inner.contents ho hs hg hi hb hl, hb j]
  · obtain ⟨u,hu⟩ := Inner.axes (b := d.topBlock) (c := e.topBlock) hg hi (by
      intro k
      rw [hd.2.2.1,he.2.2.1,hb k])
    refine ⟨u,fun x ↦ ?_⟩
    simp only [UnitaryBlockDatum.lowestWeight,hu,← hr,hθ,ht]
    ring
  obtain ⟨v,hv⟩ := Inner.axes (b := d.bottomBlock) (c := e.bottomBlock) hg hi (by
    intro k
    rw [hd.2.2.2.1,he.2.2.2.1,hb k])
  refine ⟨v,fun x ↦ ?_⟩
  simp only [UnitaryBlockDatum.lowestWeight,hv,← hr,hθ,ht]
  ring

end Upq.Aq.Blocks
end
