import Upq.Cuts

/-! # Summation by parts for a finite family of blocks -/

noncomputable section
open Finset
namespace Upq

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The coordinates in blocks of content strictly greater than the kth.
The indexing of ClassicalFPP lists contents in increasing order. -/
def above (f : ι → Fin n) (k : ℕ) := univ.filter fun i ↦ k < (f i).val

@[simp] theorem mem_above {f : ι → Fin n} {k : ℕ} {i : ι} :
    i ∈ above f k ↔ k < (f i).val := by simp [above]

private def extendCenter (c : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then c ⟨k,h⟩ else 0

private theorem telescope (c : Fin n → ℝ) (j : Fin n) :
    ∑ k ∈ range (n-1), (if k < j.val then extendCenter c (k+1) - extendCenter c k else 0) =
      c j - extendCenter c 0 := by
  rw [← sum_filter]
  have he : (range (n-1)).filter (fun k ↦ k < j.val) = range j.val := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [he, sum_range_sub]
  simp [extendCenter]

theorem sum_by_blocks (f : ι → Fin n) (c : Fin n → ℝ) (d : ι → ℝ)
    (hd : ∑ i, d i = 0) :
    ∑ i, c (f i) * d i = ∑ k ∈ range (n-1),
      ((if h : k + 1 < n then c ⟨k+1,h⟩ - c ⟨k, by omega⟩ else 0) * ∑ i ∈ above f k, d i) := by
  calc
    _ = ∑ i, (c (f i) - extendCenter c 0) * d i := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, hd, mul_zero, sub_zero]
    _ = _ := by
      simp_rw [← telescope, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [dif_pos (by omega), above, sum_filter, mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [extendCenter, dif_pos (show k+1 < n by omega), dif_pos (show k < n by omega)]
      split <;> simp

/-- A strictly increasing choice of centers detects every strict partial
sum inequality. This includes ties among coordinates of an individual block. -/
theorem strict_block_sums (f : ι → Fin n) {c : Fin n → ℝ} (hc : StrictMono c) (d : ι → ℝ)
    (hd : ∑ i, d i = 0) (hp : ∀ k, 0 ≤ ∑ i ∈ above f k, d i) :
    0 ≤ ∑ i, c (f i) * d i ∧
      ((∑ i, c (f i) * d i) = 0 → ∀ k, ∑ i ∈ above f k, d i = 0) := by
  rw [sum_by_blocks f c d hd]
  let g := fun k : ℕ ↦ if h : k + 1 < n then c ⟨k+1,h⟩ - c ⟨k, by omega⟩ else 0
  have hg (k : ℕ) (hk : k ∈ range (n-1)) : 0 < g k := by
    have hk' := mem_range.mp hk
    dsimp [g]
    rw [dif_pos (by omega)]
    exact sub_pos.mpr (hc (show (⟨k,by omega⟩ : Fin n) < ⟨k+1,by omega⟩ by exact Nat.lt_succ_self _))
  have hpos (k : ℕ) (hk : k ∈ range (n-1)) : 0 ≤ g k * ∑ i ∈ above f k, d i :=
    mul_nonneg (hg k hk).le (hp k)
  refine ⟨sum_nonneg hpos, ?_⟩
  intro h k
  by_cases hk : k ∈ range (n-1)
  · have hz := (sum_eq_zero_iff_of_nonneg hpos).mp h k hk
    exact (mul_eq_zero.mp hz).resolve_left (hg k hk).ne'
  · have he : above f k = ∅ := by
      ext i
      simp only [mem_above, notMem_empty, iff_false]
      rw [mem_range] at hk
      omega
    rw [he, sum_empty]

end Upq
