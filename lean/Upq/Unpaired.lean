import Upq.BlockEquality

/-! # Removing all paired coordinates of the real parabolic induction -/

noncomputable section
open Finset ClassicalFPP ClassicalFPP.UnitaryRows
namespace Upq.Blocks
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The two multiplicities in a block of the discrete series factor.
Each is either zero or one, and they cannot both be positive. -/
def pairs (i : Fin d.length) : ℝ := min (d.block i).topSize (d.block i).bottomSize

def remTop (i : Fin d.length) : ℝ := (d.block i).topSize - pairs d i

def remBot (i : Fin d.length) : ℝ := (d.block i).bottomSize - pairs d i

def color (i : Fin d.length) : ℤ := ((d.block i).topSize : ℤ) - (d.block i).bottomSize

/-- The angular part of the GL(1,ℂ) characters in one block. -/
def angular (i : Fin d.length) := pairs d i * (2 * (d.block i).content)

/-- The compact half sum on the unpaired coordinates, extended by zero
on each block having no such coordinate. -/
def compactHalf (i : Fin d.length) : ℝ :=
  (remTop d i * orderedSkewSum (remTop d) i + remBot d i * orderedSkewSum (remBot d) i) / 2

/-- The discrete series parameter plus ρₙ−ρ꜀ on the remaining rows. -/
def discreteBase (i : Fin d.length) : ℝ :=
  let change := (orderedSkewSum (remBot d) i - orderedSkewSum (remTop d) i) / 2
  remTop d i * ((d.block i).content + change) +
    remBot d i * ((d.block i).content - change)

def blockSum (x : Index p q → ℝ) (i : Fin d.length) :=
  ∑ j ∈ univ.filter (fun j ↦ label d j = i), x j

theorem sum_above (x : Index p q → ℝ) (k : ℕ) :
    ∑ j ∈ above (label d) k, x j =
      ∑ i ∈ above (id : Fin d.length → Fin d.length) k, blockSum d x i := by
  rw [above, sum_filter, ← sum_fiberwise univ (label d), above, sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [id_eq, blockSum]
  split
  · rename_i hi
    exact sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2, if_pos hi]
  · rename_i hi
    exact sum_eq_zero fun j hj ↦ by rw [(mem_filter.mp hj).2, if_neg hi]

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

theorem skew_remove {n : ℕ} (f g : Fin n → ℝ) (i : Fin n) :
    orderedSkewSum (fun k ↦ f k - g k) i = orderedSkewSum f i - orderedSkewSum g i := by
  have h (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a - b else 0) = (if P then a else 0) - (if P then b else 0) := by
    split <;> simp
  simp only [orderedSkewSum, h, sum_sub_distrib]
  ring

theorem no_offset_unpaired (hd : d.IsValid) (i : Fin d.length) :
    (remTop d i - remBot d i) * offset d i = 0 := by
  have h := (hd.1 i).2.1
  cases he : (d.block i).shape <;>
    simp only [he] at h <;>
    simp [offset, UnitaryBlock.orientationOffset, he, remTop, remBot, h]

/-- Removing pairs leaves the difference of the two row sizes unchanged.
On a remaining coordinate the orientation term is zero. -/
theorem block_decomposition (hd : d.IsValid) (i : Fin d.length) :
    blockSum d (Upq.entry d.lowestWeight) i = angular d i + discreteBase d i := by
  have ht : orderedSkewSum (remTop d) i =
      d.noncompactShift false i - orderedSkewSum (pairs d) i :=
    skew_remove (fun j ↦ ((d.block j).topSize : ℝ)) (pairs d) i
  have hb : orderedSkewSum (remBot d) i =
      d.noncompactShift true i - orderedSkewSum (pairs d) i :=
    skew_remove (fun j ↦ ((d.block j).bottomSize : ℝ)) (pairs d) i
  have he := d.entry_sum true i
  have ho := no_offset_unpaired d hd i
  simp only [offset, remTop, remBot] at ho
  rw [base_blockSum d hd, discreteBase, hb, ht]
  simp only [UnitaryBlockDatum.entry, if_true, Bool.not_true, Bool.false_eq_true, if_false,
    angular, remTop, remBot] at he ⊢
  linear_combination ((d.block i).topSize + (d.block i).bottomSize : ℝ) / 2 * he + ho

end Upq.Blocks
