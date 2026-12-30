import Upq.Aq.RangeTheorems
import AlgebraicFPP.Symplectic.UnitaryInducingOrientations

/-! # Langlands parameters in block coordinates

The signature of an unmatched entry, as well as the orientation of a
tempered parallelogram, is part of the parameter. Keeping only the
infinitesimal character would lose both pieces of information. -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq

abbrev Blocks := Multiset UnitaryBlock

namespace Blocks

def Valid (D : Blocks) (p q : ℕ) : Prop :=
  (D.map UnitaryBlock.topSize).sum = p ∧
  (D.map UnitaryBlock.bottomSize).sum = q ∧
  (D.map UnitaryBlock.twiceContent).Nodup ∧
  ∀ b ∈ D, b.IsValid ∧
    (b.twiceContent + (p:ℤ) + q + (if b.shape = .rectangle then 0 else 1)) % 2 = 0

/-- A label in the sense of Wong–Zhang, Definition 2.5, Method I.
The lowest type and the selected constituent use the given module. -/
def Labels {p q : ℕ} (D : Blocks) (G : UnitaryPair p q) (X : Representations.{0} G.pair) : Prop :=
  D.Valid p q ∧ ∃ d : UnitaryBlockDatum p q, d.IsValid ∧
    (List.ofFn d.block : Multiset UnitaryBlock) = D ∧
    (∃ μ : Dominant p q, μ.val = d.lowestWeight ∧ G.Lowest X μ) ∧
    G.coords.InInducedSeries d X

def Coordinates (D : Blocks) (N : ℕ) (L : Multiset ℤ) : Prop :=
  D.bind (fun b ↦ (b.signedCoordinateList : Multiset ℝ)) =
    L.map (fun t : ℤ ↦ (t : ℝ) + (1 - (N : ℝ))/2)

theorem Coordinates.mem {D : Blocks} {N : ℕ} {L : Multiset ℤ}
    (h : D.Coordinates N L) {b : UnitaryBlock} (hb : b ∈ D)
    {x : ℝ} (hx : x ∈ b.signedCoordinateList) :
    ∃ k ∈ L, (k : ℝ) + (1 - (N : ℝ))/2 = x := by
  apply Multiset.mem_map.mp
  unfold Coordinates at h
  rw [← h]
  exact Multiset.mem_bind.mpr ⟨b,hb,hx⟩

/-- The center of a block is between two coordinates of the block. -/
theorem bounds {b : UnitaryBlock} (hb : b.IsValid) :
    ∃ x ∈ b.signedCoordinateList, ∃ y ∈ b.signedCoordinateList,
      x ≤ b.content ∧ b.content ≤ y := by
  by_cases h : b.topSize = b.bottomSize
  · have hp := hb.1
    let i : Fin (min b.topSize b.bottomSize) := ⟨0,by omega⟩
    exact ⟨_,(b.mem_signedCoordinateList_iff _).mpr (.inl ⟨i,.inr rfl⟩),
      _,(b.mem_signedCoordinateList_iff _).mpr (.inl ⟨i,.inl rfl⟩),
      sub_le_self _ (hb.2.2.2 i),le_add_of_nonneg_right (hb.2.2.2 i)⟩
  · have he := (b.mem_signedCoordinateList_iff b.content).mpr (.inr ⟨h,rfl⟩)
    exact ⟨_,he,_,he,le_rfl,le_rfl⟩

theorem Coordinates.bracket {D : Blocks} {N : ℕ} {L : Multiset ℤ}
    (h : D.Coordinates N L) {b : UnitaryBlock} (hb : b ∈ D) (hv : b.IsValid) :
    ∃ i ∈ L, ∃ j ∈ L, 2*i + 1 - N ≤ b.twiceContent ∧ b.twiceContent ≤ 2*j + 1 - N := by
  obtain ⟨x,hx,y,hy,hl,hr⟩ := bounds hv
  obtain ⟨i,hi,rfl⟩ := h.mem hb hx
  obtain ⟨j,hj,rfl⟩ := h.mem hb hy
  unfold UnitaryBlock.content at hl hr
  refine ⟨i,hi,j,hj,?_,?_⟩
  · have : 2*(i:ℝ)+1-(N:ℝ) ≤ b.twiceContent := by linarith
    exact_mod_cast this
  · have : (b.twiceContent:ℝ) ≤ 2*(j:ℝ)+1-(N:ℝ) := by linarith
    exact_mod_cast this

end Blocks
end Upq.Aq
