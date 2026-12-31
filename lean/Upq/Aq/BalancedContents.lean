import Upq.Parabolic
import Upq.Aq.GeneratedQuotient

/-! # A bounded lowest compact type determines the balanced blocks -/

noncomputable section
open ClassicalFPP Finset
open Upq.Blocks
namespace Upq.Blocks
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

def blockSum (x : Index p q → ℝ) (i : Fin d.length) :=
  ∑ j ∈ univ.filter (fun j ↦ label d j = i), x j

theorem base_blockSum (hd : d.IsValid) (i : Fin d.length) :
    blockSum d (Upq.entry d.lowestWeight) i =
      ((d.block i).topSize : ℝ) * d.entry true i + (d.block i).bottomSize * d.entry false i := by
  rw [blockSum, sum_filter, Fintype.sum_sum_type]
  change (∑ j, if d.topBlock j = i then d.lowestWeight.top j else 0) +
    (∑ j, if d.bottomBlock j = i then d.lowestWeight.bottom j else 0) = _
  rw [← sum_filter, ← sum_filter]
  congr 1
  · calc
      _ = ∑ _j ∈ univ.filter (fun j ↦ d.topBlock j = i), d.entry true i := by
        apply sum_congr rfl
        intro j hj
        change d.entry true (d.topBlock j) = _
        rw [(mem_filter.mp hj).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hd.2.2.1]
  · calc
      _ = ∑ _j ∈ univ.filter (fun j ↦ d.bottomBlock j = i), d.entry false i := by
        apply sum_congr rfl
        intro j hj
        change d.entry false (d.bottomBlock j) = _
        rw [(mem_filter.mp hj).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hd.2.2.2.1]

end Upq.Blocks

namespace Upq.Aq.Blocks
variable {p q h : ℕ} {d : UnitaryBlockDatum p q} {μ : UnitaryWeight p q}

theorem block_total (he : Equality d μ) (ht : total μ = total d.lowestWeight)
    (k : Fin d.length) :
    blockSum d (Upq.entry μ) k = blockSum d (Upq.entry d.lowestWeight) k := by
  let T (i : ℕ) := univ.filter (fun j ↦ i ≤ (label d j).val)
  have eq (i : ℕ) : sumOn μ (T i) = sumOn d.lowestWeight (T i) := by
    cases i with
    | zero => simpa [T,total,sumOn] using ht
    | succ i => exact he.partialSums i
  have diff (x : UnitaryWeight p q) :
      blockSum d (Upq.entry x) k = sumOn x (T k.val) - sumOn x (T (k.val+1)) := by
    simp only [blockSum,sumOn,T,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> first | omega | simp
  rw [diff,diff,eq,eq]

/-- In a balanced block the two entries add to twice the content,
independently of a possible reversal of the orientation. -/
theorem balanced_bound (hd : d.IsValid) (he : Equality d μ) (ht : total μ = total d.lowestWeight)
    (hu : ∀ i, μ.top i = 0) (hl : ∀ i, |μ.bottom i| ≤ (h : ℝ))
    (k : Fin d.length) (hs : (d.block k).topSize = (d.block k).bottomSize) :
    |(d.block k).twiceContent| ≤ (h:ℤ) := by
  have hn : 0 < (d.block k).bottomSize := by have := (hd.1 k).1; omega
  obtain ⟨j,hj⟩ := card_pos.mp ((hd.2.2.2.1 k).symm ▸ hn :
    0 < (univ.filter fun i ↦ d.bottomBlock i = k).card)
  have hsum : blockSum d (Upq.entry μ) k = (d.block k).bottomSize * μ.bottom j := by
    rw [blockSum,sum_filter,Fintype.sum_sum_type]
    change (∑ i, if d.topBlock i = k then μ.top i else 0) +
      (∑ i, if d.bottomBlock i = k then μ.bottom i else 0) = _
    simp only [hu,ite_self,sum_const_zero,zero_add,← sum_filter]
    rw [← hd.2.2.2.1,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    exact he.bottomConstant _ _ ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [block_total he ht,base_blockSum d hd,hs,← mul_add] at hsum
  have hrow := mul_left_cancel₀ (show ((d.block k).bottomSize : ℝ) ≠ 0 by positivity) hsum
  have hx := d.entry_sum true k
  change d.entry true k + d.entry false k = _ at hx
  rw [hrow,UnitaryBlock.content] at hx
  have hb := hl j
  rw [show μ.bottom j = ((d.block k).twiceContent : ℝ) by linarith] at hb
  exact_mod_cast hb

private def excess (d : UnitaryBlockDatum p q) (j : Fin d.length) : ℝ :=
  ((d.block j).topSize : ℝ) - (d.block j).bottomSize

private def before (d : UnitaryBlockDatum p q) (k : Fin d.length) :=
  ∑ j, if j < k then excess d j else 0

private def after (d : UnitaryBlockDatum p q) (k : Fin d.length) :=
  ∑ j, if k < j then excess d j else 0

private theorem excess_total (hd : d.IsValid) (hp : p = q + h) (k : Fin d.length) :
    before d k + excess d k + after d k = (h:ℝ) := by
  have hs : ∑ j, excess d j = (h:ℝ) := by
    unfold excess
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,
      size_sum d.topBlock _ hd.2.2.1,size_sum d.bottomBlock _ hd.2.2.2.1,hp]
    simp
  rw [← hs]
  have hk : excess d k = ∑ j, if j = k then excess d j else 0 := by simp
  rw [hk,before,after,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j k with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]

private theorem excess_diff (d : UnitaryBlockDatum p q) (k : Fin d.length) :
    before d k - after d k = d.noncompactShift false k - d.noncompactShift true k := by
  simp only [before,after,excess,UnitaryBlockDatum.noncompactShift,Bool.false_eq_true,
    if_false,if_true,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

private theorem extreme_bounds (hd : d.IsValid) (hp : p = q + h) (he : Equality d μ)
    (hu : ∀ i, μ.top i = 0) (hl : ∀ i, |μ.bottom i| ≤ (h : ℝ))
    (k : Fin d.length) (hk : (d.block k).topSize ≠ (d.block k).bottomSize) :
    (before d k = 0 → 1 - (h:ℤ) ≤ (d.block k).twiceContent) ∧
    (after d k = 0 → (d.block k).twiceContent ≤ (h:ℤ) - 1) := by
  have hshape : (d.block k).shape = .trapezoid := by
    have ha := (hd.1 k).2.1
    cases e : (d.block k).shape <;> simp [e] at ha ⊢ <;> omega
  have ho : (d.block k).orientationOffset = 0 := by simp [UnitaryBlock.orientationOffset,hshape]
  have ht := excess_total hd hp k
  have hdif := excess_diff d k
  have hh := SectionFour.LevelRefinement.half_sum_blocks d k
  have hw := size_diff (hd.1 k)
  rcases lt_or_gt_of_ne hk with hb|ha
  · have hsize : (d.block k).bottomSize = (d.block k).topSize + 1 := by omega
    have hx : excess d k = -1 := by simp [excess,hsize]
    have hn : 0 < (d.block k).bottomSize := by omega
    obtain ⟨j,hj⟩ := card_pos.mp ((hd.2.2.2.1 k).symm ▸ hn :
      0 < (univ.filter fun i ↦ d.bottomBlock i = k).card)
    have heq := he.bottomChoice j
    simp only [UnitaryBlockDatum.lowestWeight,Upq.Blocks.offset,(mem_filter.mp hj).2,ho,neg_zero,
      mul_zero,sub_zero,or_self,UnitaryBlock.content] at heq
    have hy := abs_le.mp (hl j)
    constructor
    · intro hz
      have : 1 - (h:ℝ) ≤ (d.block k).twiceContent := by linarith
      exact_mod_cast this
    intro hz
    have : ((d.block k).twiceContent:ℝ) ≤ (h:ℝ) - 1 := by linarith
    exact_mod_cast this
  · have hsize : (d.block k).topSize = (d.block k).bottomSize + 1 := by omega
    have hx : excess d k = 1 := by simp [excess,hsize]
    have hn : 0 < (d.block k).topSize := by omega
    obtain ⟨i,hi⟩ := card_pos.mp ((hd.2.2.1 k).symm ▸ hn :
      0 < (univ.filter fun i ↦ d.topBlock i = k).card)
    have heq := he.topChoice i
    simp only [UnitaryBlockDatum.lowestWeight,Upq.Blocks.offset,(mem_filter.mp hi).2,ho,
      mul_zero,sub_zero,or_self,UnitaryBlock.content,hu] at heq
    constructor
    · intro hz
      have : 1 - (h:ℝ) ≤ (d.block k).twiceContent := by linarith
      exact_mod_cast this
    intro hz
    have : ((d.block k).twiceContent:ℝ) ≤ (h:ℝ) - 1 := by linarith
    exact_mod_cast this

/-- At the first and last unbalanced blocks the size differences
telescope. Strict increase of contents bounds all intermediate blocks. -/
theorem centered_of_lowest (hd : d.IsValid) (hp : p = q + h) (he : Equality d μ)
    (ht : total μ = total d.lowestWeight) (hu : ∀ i, μ.top i = 0)
    (hl : ∀ i, |μ.bottom i| ≤ (h : ℝ)) : (unordered d).Centered h := by
  apply centered (valid hd) hp
  intro b hb
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hb)
  by_cases hk : (d.block k).topSize = (d.block k).bottomSize
  · exact balanced_bound hd he ht hu hl k hk
  let s := univ.filter fun i ↦ (d.block i).topSize ≠ (d.block i).bottomSize
  have hm : k ∈ s := mem_filter.mpr ⟨mem_univ _,hk⟩
  let hn : s.Nonempty := ⟨k,hm⟩
  have lo := (extreme_bounds hd hp he hu hl (s.min' hn) (mem_filter.mp (min'_mem s hn)).2).1 (by
    apply sum_eq_zero
    intro i _
    split
    · rename_i hi
      have hw : (d.block i).topSize = (d.block i).bottomSize := by
        by_contra e
        exact hi.not_ge (min'_le s i (mem_filter.mpr ⟨mem_univ _,e⟩))
      simp [excess,hw]
    rfl)
  have hi := (extreme_bounds hd hp he hu hl (s.max' hn) (mem_filter.mp (max'_mem s hn)).2).2 (by
    apply sum_eq_zero
    intro i _
    split
    · rename_i hi
      have hw : (d.block i).topSize = (d.block i).bottomSize := by
        by_contra e
        exact hi.not_ge (le_max' s i (mem_filter.mpr ⟨mem_univ _,e⟩))
      simp [excess,hw]
    rfl)
  have h₁ := lo.trans ((strict_content hd).monotone (min'_le s k hm))
  have h₂ := ((strict_content hd).monotone (le_max' s k hm)).trans hi
  rw [abs_le]
  omega

end Upq.Aq.Blocks
