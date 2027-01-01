import ClassicalFPP.SectionFourUnitaryBlockContent
import Upq.Aq.OrderedParameters

/-! # Recovery of all block contents from a lowest compact type -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n : ℕ} {d e : UnitaryBlockDatum p q}

namespace Lowest

theorem occupied (hd : d.IsValid) (k : Fin d.length) :
    (∃ i, d.topBlock i = k) ∨ (∃ j, d.bottomBlock j = k) := by
  have h := (hd.1 k).1
  rw [← hd.2.2.1 k,← hd.2.2.2.1 k,Nat.add_pos_iff_pos_or_pos,card_pos,card_pos] at h
  simpa only [Finset.Nonempty,mem_filter,mem_univ,true_and] using h

theorem top (hd : d.IsValid) (he : e.IsValid) (h : d.lowestWeight = e.lowestWeight)
    (i : Fin p) :
    (d.block (d.topBlock i)).twiceContent = (e.block (e.topBlock i)).twiceContent := by
  have hu := unitaryDatum_topSite_content d hd i
  rw [h,unitaryDatum_topSite_content e he i] at hu
  simp only [UnitaryBlock.content,sub_left_inj,div_left_inj' (by norm_num : (2:ℝ) ≠ 0),
    Int.cast_inj] at hu
  exact hu.symm

theorem bottom (hd : d.IsValid) (he : e.IsValid) (h : d.lowestWeight = e.lowestWeight)
    (i : Fin q) :
    (d.block (d.bottomBlock i)).twiceContent = (e.block (e.bottomBlock i)).twiceContent := by
  have hu := unitaryDatum_bottomSite_content d hd i
  rw [h,unitaryDatum_bottomSite_content e he i] at hu
  simp only [UnitaryBlock.content,sub_left_inj,div_left_inj' (by norm_num : (2:ℝ) ≠ 0),
    Int.cast_inj] at hu
  exact hu.symm

theorem subset (hd : d.IsValid) (he : e.IsValid) (h : d.lowestWeight = e.lowestWeight) :
    (unordered d).map UnitaryBlock.twiceContent ≤ (unordered e).map UnitaryBlock.twiceContent := by
  apply (Multiset.le_iff_subset (valid hd).2.2.1).mpr
  intro x hx
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨k,rfl⟩ := block_index hb
  rcases occupied hd k with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact Multiset.mem_map.mpr ⟨_,block_mem e _,(top hd he h i).symm⟩
  exact Multiset.mem_map.mpr ⟨_,block_mem e _,(bottom hd he h j).symm⟩

theorem contents (hd : d.IsValid) (he : e.IsValid) (h : d.lowestWeight = e.lowestWeight) :
    List.ofFn (UnitaryBlock.twiceContent ∘ d.block) =
      List.ofFn (UnitaryBlock.twiceContent ∘ e.block) := by
  have H := le_antisymm (subset hd he h) (subset he hd h.symm)
  rw [unordered,unordered,Multiset.map_coe,Multiset.map_coe,List.map_ofFn,List.map_ofFn,
    Multiset.coe_eq_coe] at H
  exact H.eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr fun _ _ h ↦ (content_strict hd h).le)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ (content_strict he h).le)

end Lowest

end Upq.Aq.Blocks
end
