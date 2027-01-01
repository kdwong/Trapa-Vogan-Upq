import Upq.Aq.WeightContents

/-! # Recovery of a tempered parameter from its lowest compact type -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n : ℕ} {d e : UnitaryBlockDatum p q}

/-- All exponents, including those in a parallelogram, vanish. -/
def ZeroSplit (d : UnitaryBlockDatum p q) : Prop := ∀ k j, (d.block k).exponent j = 0

namespace Lowest
variable {x y : Fin n → UnitaryBlock} {u : Fin p → Fin n} {v : Fin q → Fin n}

private theorem unique {b c : UnitaryBlock} (hb : b.IsValid) (hc : c.IsValid)
    (ht : b.topSize = c.topSize) (hs : b.bottomSize = c.bottomSize)
    (he : b.twiceContent = c.twiceContent) (h : b.orientationOffset = c.orientationOffset)
    (hz : ∀ i, b.exponent i = 0) (hw : ∀ i, c.exponent i = 0) : b = c := by
  have hf : b.shape = c.shape := by
    have a := hb.2.1
    have d := hc.2.1
    cases u : b.shape <;> cases v : c.shape <;>
      simp [UnitaryBlock.orientationOffset,u,v] at a d h ⊢ <;> first | omega | linarith
  obtain ⟨r,s,t,j,f⟩ := b
  obtain ⟨r',s',t',j',f'⟩ := c
  dsimp only at ht hs he hf hz hw
  subst r' s' t' j'
  rw [funext fun i ↦ (hz i).trans (hw i).symm]

private theorem blocks
    (hd : (UnitaryBlockDatum.mk n x u v).IsValid)
    (he : (UnitaryBlockDatum.mk n y u v).IsValid)
    (hz : ZeroSplit (UnitaryBlockDatum.mk n x u v))
    (hw : ZeroSplit (UnitaryBlockDatum.mk n y u v))
    (h : (UnitaryBlockDatum.mk n x u v).lowestWeight = (UnitaryBlockDatum.mk n y u v).lowestWeight)
    (hc : UnitaryBlock.twiceContent ∘ x = UnitaryBlock.twiceContent ∘ y) : x = y := by
  have ht (k) : (x k).topSize = (y k).topSize := (hd.2.2.1 k).symm.trans (he.2.2.1 k)
  have hs (k) : (x k).bottomSize = (y k).bottomSize :=
    (hd.2.2.2.1 k).symm.trans (he.2.2.2.1 k)
  have hm (k) : (x k).twiceContent = (y k).twiceContent := congrFun hc k
  funext k
  refine unique (hd.1 k) (he.1 k) (ht k) (hs k) (hm k) ?_ (hz k) (hw k)
  rcases occupied hd k with ⟨i,rfl⟩|⟨j,rfl⟩
  · have hu := congrArg (fun a ↦ a.top i) h
    simp only [UnitaryBlockDatum.lowestWeight,UnitaryBlockDatum.rhoRadical,
      UnitaryBlockDatum.noncompactShift,UnitaryBlock.content,ht,hs,hm,if_true] at hu
    exact add_left_cancel (add_right_cancel hu)
  have hu := congrArg (fun a ↦ a.bottom j) h
  simp only [UnitaryBlockDatum.lowestWeight,UnitaryBlockDatum.rhoRadical,
    UnitaryBlockDatum.noncompactShift,UnitaryBlock.content,ht,hs,hm,Bool.false_eq_true,if_false] at hu
  exact sub_right_injective (add_right_cancel hu)

theorem injective (hd : d.IsValid) (he : e.IsValid) (hz : ZeroSplit d) (hw : ZeroSplit e)
    (h : d.lowestWeight = e.lowestWeight) : d = e := by
  have hm := contents hd he h
  have hl : d.length = e.length := by simpa using congrArg List.length hm
  obtain ⟨m,x,u,v⟩ := d
  obtain ⟨n,y,a,b⟩ := e
  change m = n at hl
  subst n
  have hc : UnitaryBlock.twiceContent ∘ x = UnitaryBlock.twiceContent ∘ y :=
    List.ofFn_injective hm
  have ht : u = a := by
    funext i
    exact (content_strict he).injective ((congrFun hc (u i)).symm.trans (top hd he h i))
  have hs : v = b := by
    funext j
    exact (content_strict he).injective ((congrFun hc (v j)).symm.trans (bottom hd he h j))
  subst a b
  rw [blocks hd he hz hw h hc]

end Lowest

end Upq.Aq.Blocks
end
