import Upq.Aq.OrderedParameters
import Upq.Aq.MethodPairs

/-! # The signature and the ordered tempered datum after removing positive exponents -/

noncomputable section
open ClassicalFPP
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
open Pf
variable {p q m n : ℕ} {D E : Blocks} {d : UnitaryBlockDatum p q}

open Multiset

theorem residual_sizes (D : Blocks) :
    (D.tempered.map UnitaryBlock.topSize).sum + D.positive.card =
        (D.map UnitaryBlock.topSize).sum ∧
    (D.tempered.map UnitaryBlock.bottomSize).sum + D.positive.card =
        (D.map UnitaryBlock.bottomSize).sum := by
  induction D using Multiset.induction_on with
  | empty => simp [tempered,positive]
  | @cons b D ih =>
    have hb := remainder_sizes b
    simp only [tempered,positive,cons_bind,map_cons,sum_cons,card_add,Multiset.map_add,
      sum_add,temperedPart] at *
    split <;> simp only [map_singleton,sum_singleton,Multiset.map_zero,sum_zero] <;> omega

theorem residual_contents (D : Blocks) :
    D.tempered.map UnitaryBlock.twiceContent ≤ D.map UnitaryBlock.twiceContent := by
  induction D using Multiset.induction_on with
  | empty => simp [tempered]
  | @cons b D ih =>
    rw [tempered,cons_bind,Multiset.map_add,map_cons,← Multiset.singleton_add,temperedPart]
    exact add_le_add (by split; exact le_rfl; exact zero_le _) ih

theorem Valid.tempered_param (hd : D.Valid p q) :
    Valid D.tempered (p-D.positive.card) (q-D.positive.card) := by
  obtain ⟨h,h'⟩ := residual_sizes D
  rw [hd.1] at h
  rw [hd.2.1] at h'
  refine ⟨by omega,by omega,nodup_of_le (residual_contents D) hd.2.2.1,?_⟩
  intro b hb
  obtain ⟨a,ha,hb⟩ := mem_bind.mp hb
  obtain ⟨hv,hp⟩ := hd.2.2.2 a ha
  obtain ⟨hu,hc,hs,_⟩ := tempered_valid hv hb
  refine ⟨hu,?_⟩
  rw [hc,hs]
  omega

/-- A residual group and an ordered parameter with zero split part,
including the case of rank zero. -/
theorem residual (hd : D.Valid p q) :
    ∃ e : UnitaryBlockDatum (p-D.positive.card) (q-D.positive.card),
      e.IsValid ∧ unordered e = D.tempered ∧ ∀ k j, (e.block k).exponent j = 0 := by
  obtain ⟨e,he,hm⟩ := hd.tempered_param.ordered
  refine ⟨e,he,hm,?_⟩
  intro k
  have h := block_mem e k
  rw [hm] at h
  obtain ⟨a,ha,hb⟩ := mem_bind.mp h
  exact (tempered_valid (hd.2.2.2 _ ha).1 hb).2.2.2

theorem positive_eq (D : Blocks) :
    D.positive = D.paired.filter (fun c ↦ 0 < c.2) := by
  rw [positive,paired,Multiset.filter_bind]
  exact Multiset.bind_congr fun b _ ↦ by rw [Multiset.filter_map,expanding,Finset.filter_val]; rfl

private theorem remaining_pairs {b : UnitaryBlock} (hb : b.IsValid) :
    Finset.univ.val.map (fun i ↦ (b.twiceContent,b.exponent i)) =
      expanding b + paired (temperedPart b) := by
  have h := congrArg (Multiset.map (fun t ↦ (b.twiceContent,t))) (exponents hb)
  rw [← Fin.univ_val_map,Multiset.map_map,Multiset.map_add,Multiset.map_replicate,
    Multiset.map_map] at h
  have he : (expanding b).map ((fun t ↦ (b.twiceContent,t)) ∘ Prod.snd) = expanding b := by
    rw [expanding,Multiset.map_map]
    rfl
  rw [he] at h
  refine h.trans (congrArg (expanding b + ·) ?_)
  have hs := remainder_sizes b
  rw [temperedPart]
  split
  · simp only [paired,Multiset.singleton_bind,remainder,Multiset.map_const',
      Finset.card_val,Finset.card_univ,Fintype.card_fin]
    congr 1
    omega
  · rename_i hn
    have hz : min b.topSize b.bottomSize - (expanding b).card = 0 := by omega
    simp [hz,paired]

theorem paired_split (hd : D.Valid p q) :
    D.paired = D.positive + paired D.tempered := by
  rw [paired,positive,tempered,paired,Multiset.bind_assoc,← Multiset.bind_add]
  exact Multiset.bind_congr fun b hb ↦ remaining_pairs (hd.2.2.2 b hb).1

theorem split_slots (hd : d.IsValid) :
    let D := unordered d
    ∃ e : UnitaryBlockDatum (p-D.positive.card) (q-D.positive.card),
      e.IsValid ∧ unordered e = D.tempered ∧ (∀ k j, (e.block k).exponent j = 0) ∧
      enum (characterAt d) = D.positive + enum (characterAt e) ∧
      ∀ c ∈ D.positive, 0 < c.2 := by
  obtain ⟨e,he,hM,hz⟩ := residual (valid hd)
  refine ⟨e,he,hM,hz,?_,?_⟩
  · rw [paired_slots,paired_slots,hM]
    exact paired_split (valid hd)
  intro c hc
  rw [positive_eq] at hc
  exact (mem_filter.mp hc).2

end Upq.Aq.Blocks
end
