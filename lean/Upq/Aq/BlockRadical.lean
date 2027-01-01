import Upq.Aq.BlockEnumeration

/-! # The half-sum of roots on the ordered factors -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
open Pf
variable {p q m n : ℕ} {D E : Blocks} {d : UnitaryBlockDatum p q}

def rank (D : Blocks) : ℤ :=
  ((D.map UnitaryBlock.topSize).sum : ℤ) + (D.map UnitaryBlock.bottomSize).sum

/-- Twice the half-sum of off-block roots on a block of doubled content t. -/
def radical (D : Blocks) (t : ℤ) : ℤ :=
  rank (D.filter fun b ↦ b.twiceContent < t) - rank (D.filter fun b ↦ t < b.twiceContent)

def weight (d : UnitaryBlockDatum p q) (k : Fin d.length) : ℤ :=
  (d.block k).topSize + ((d.block k).bottomSize : ℤ)

theorem rank_part (d : UnitaryBlockDatum p q) (P : UnitaryBlock → Prop) [DecidablePred P] :
    rank ((unordered d).filter P) =
      ∑ j, if P (d.block j) then weight d j else 0 := by
  rw [unordered,← Fin.univ_val_map,Multiset.filter_map,rank,Multiset.map_map,Multiset.map_map]
  change ((∑ i ∈ univ.filter (fun j ↦ P (d.block j)), (d.block i).topSize : ℕ) : ℤ) +
    ((∑ i ∈ univ.filter (fun j ↦ P (d.block j)), (d.block i).bottomSize : ℕ) : ℤ) = _
  rw [Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,sum_filter]
  rfl

theorem radical_index (h : StrictMono (fun j ↦ (d.block j).content)) (k : Fin d.length) :
    (unordered d).radical (d.block k).twiceContent =
      (∑ j, if j < k then weight d j else 0) - ∑ j, if k < j then weight d j else 0 := by
  have hm : StrictMono fun j ↦ (d.block j).twiceContent := by
    intro i j hij
    have he := h hij
    simp only [UnitaryBlock.content,div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
      Int.cast_lt] at he
    exact he
  rw [radical,rank_part,rank_part]
  simp only [hm.lt_iff_lt]

theorem radical_eq (h : StrictMono (fun j ↦ (d.block j).content)) (k : Fin d.length) :
    ((unordered d).radical (d.block k).twiceContent : ℝ) = 2*d.rhoRadical k := by
  rw [radical_index h]
  simp [weight,UnitaryBlockDatum.rhoRadical]
  ring

theorem leviContent_eq (h : StrictMono (fun j ↦ (d.block j).content)) (k : Fin d.length) :
    d.leviContent k = (((d.block k).twiceContent -
      (unordered d).radical (d.block k).twiceContent : ℤ) : ℝ)/2 := by
  rw [Int.cast_sub,radical_eq h,UnitaryBlockDatum.leviContent,UnitaryBlock.content]
  ring

theorem radical_size (hd : (unordered d).Valid p q)
    (h : StrictMono (fun j ↦ (d.block j).content)) (k : Fin d.length) :
    ∃ a : ℤ, (unordered d).radical (d.block k).twiceContent =
      2*a + (d.block k).topSize + (d.block k).bottomSize - (p+q : ℤ) := by
  let A := ∑ j, if j < k then weight d j else 0
  have hs : ∑ j, weight d j = (p:ℤ)+q := by
    have e := rank_part d (fun _ ↦ True)
    simp only [Multiset.filter_true,if_true,rank,hd.1,hd.2.1] at e
    exact e.symm
  have he (j : Fin d.length) :
      weight d j = (if j < k then weight d j else 0) + (if j = k then weight d j else 0) +
        (if k < j then weight d j else 0) := by
    rcases lt_trichotomy j k with e|e|e
    · simp [e,e.ne,e.not_gt]
    · simp [e]
    · simp [e,e.ne.symm,e.not_gt]
  rw [← hs,radical_index h]
  refine ⟨A,?_⟩
  rw [sum_congr (s₁ := univ) rfl (fun j _ ↦ he j),sum_add_distrib,sum_add_distrib,
    sum_ite_eq',if_pos (mem_univ _)]
  unfold A weight
  ring

end Upq.Aq.Blocks
end
