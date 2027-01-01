import Upq.Aq.BlockWitness
import Upq.Aq.Arrays

/-! # Ordering a multiset of blocks and assigning the compact coordinates -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
open Pf
variable {p q m n : ℕ} {D E : Blocks} {d : UnitaryBlockDatum p q}

theorem assign_row (w : Fin n → ℕ) (h : ∑ k, w k = m) :
    ∃ f : Fin m → Fin n, Antitone f ∧ ∀ k, (univ.filter fun i ↦ f i = k).card = w k := by
  let L := univ.val.bind fun k : Fin n ↦ Multiset.replicate (w k) k
  have hc : L.card = m := by
    simp only [L,Multiset.card_bind,Function.comp_def,Multiset.card_replicate]
    exact h
  obtain ⟨a,ha⟩ := enumerate (α := Fin m) L (by simp [hc])
  let t := Tuple.sort a
  refine ⟨(a ∘ t) ∘ Fin.revPerm, (Tuple.monotone_sort a).comp_antitone
    (by intro i j hij; simpa using hij),?_⟩
  intro k
  rw [← Fintype.card_subtype,← enum_count,enum_comp,enum_comp,ha]
  simp only [L,Multiset.count_bind,Multiset.count_replicate]
  change (∑ i, if i = k then w i else 0) = w k
  simp

theorem order_blocks (hd : D.Valid p q) :
    ∃ b : Fin D.card → UnitaryBlock, enum b = D ∧ StrictMono (fun i ↦ (b i).content) := by
  obtain ⟨a,ha⟩ := enumerate (α := Fin D.card) D (Fintype.card_fin _).symm
  let t := Tuple.sort (UnitaryBlock.twiceContent ∘ a)
  let b := a ∘ t
  have he : enum b = D := (enum_comp t a).trans ha
  have hi := hd.2.2.1
  rw [← he,enum_map,enum_ofFn,Multiset.coe_nodup,List.nodup_ofFn] at hi
  refine ⟨b,he,fun i j hij ↦ ?_⟩
  have h : (b i).twiceContent < (b j).twiceContent :=
    lt_of_le_of_ne (Tuple.monotone_sort (UnitaryBlock.twiceContent ∘ a) hij.le)
      (hi.ne hij.ne)
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

theorem has_rows (hd : D.Valid p q) :
    ∃ d : UnitaryBlockDatum p q, unordered d = D ∧
      StrictMono (fun k ↦ (d.block k).content) ∧
      (∀ k, (univ.filter fun i ↦ d.topBlock i = k).card = (d.block k).topSize) ∧
      (∀ k, (univ.filter fun j ↦ d.bottomBlock j = k).card = (d.block k).bottomSize) ∧
      Antitone d.topBlock ∧ Antitone d.bottomBlock := by
  obtain ⟨b,hb,hs⟩ := order_blocks hd
  obtain ⟨t,ht,ct⟩ := assign_row (fun i ↦ (b i).topSize) (m := p) (by
    have h := hd.1
    rw [← hb,enum_map] at h
    exact h)
  obtain ⟨u,hu,cu⟩ := assign_row (fun i ↦ (b i).bottomSize) (m := q) (by
    have h := hd.2.1
    rw [← hb,enum_map] at h
    exact h)
  exact ⟨⟨_,b,t,u⟩,(enum_ofFn b).symm.trans hb,hs,ct,cu,ht,hu⟩

end Upq.Aq.Blocks
end
