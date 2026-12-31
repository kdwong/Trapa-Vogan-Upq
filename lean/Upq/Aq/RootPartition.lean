import Upq.Aq.EulerTrace

/-! # Finiteness of the partition function for noncompact roots -/

noncomputable section
open Finset Equiv Filter
open scoped Classical
namespace Upq.Aq.Pf.Refine
variable {p q : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  (C : α → ℤ) (B : Fin q → ℤ)

/-- The negative of the weight of the top exterior power times a monomial
in the symmetric algebra of the noncompact radical. -/
def oppositeWeight (s : α → Fin q → ℕ) : Weight α q :=
  (fun i ↦ -∑ j, rootExponent (C i) (B j) (s i j),
   fun j ↦ ∑ i, rootExponent (C i) (B j) (s i j))

def rootIndices (n : ℕ) := Fintype.piFinset fun i ↦
  Fintype.piFinset fun j ↦ indicesAt n (C i) (B j)

def rootPartition (F : Formal α q) : ℂ :=
  ∑ᶠ s : α → Fin q → ℕ, if ∀ i j, C i = B j → s i j = 0 then
    F.coeff (oppositeWeight C B s) else 0

private def degree (w : Weight α q) := ∑ i, C i * w.1 i + ∑ j, B j * w.2 j

omit [DecidableEq α] in
private theorem degree_ge (s : α → Fin q → ℕ) (hs : ∀ i j, C i = B j → s i j = 0)
    (i : α) (j : Fin q) : (s i j : ℤ) ≤ degree C B (oppositeWeight C B s) := by
  suffices (∑ k, ∑ l, (s k l : ℤ)) ≤ degree C B (oppositeWeight C B s) from
    le_trans (single_le_sum (f := fun l ↦ (s i l : ℤ)) (by intros; positivity) (mem_univ j))
      ((single_le_sum (f := fun k ↦ ∑ l, (s k l : ℤ)) (by intros; positivity) (mem_univ i)).trans this)
  simp only [degree,oppositeWeight,mul_neg,mul_sum,← sum_neg_distrib]
  rw [sum_comm (f := fun j i ↦ B j * rootExponent (C i) (B j) (s i j)), ← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ ↦ ?_
  rcases lt_trichotomy (C k) (B l) with h|h|h
  · simp only [rootExponent,if_pos h,Nat.cast_add,Nat.cast_one]
    nlinarith
  · simp [rootExponent, hs k l h, h]
  · simp only [rootExponent,if_neg h.not_gt,if_pos h,Nat.cast_add,Nat.cast_one]
    nlinarith

theorem rootPartition_stable (F : Formal α q) :
    ∀ᶠ n : ℕ in atTop, ∑ s ∈ rootIndices C B n, F.coeff (oppositeWeight C B s) =
      rootPartition C B F := by
  filter_upwards [eventually_gt_atTop (F.coeff.support.sup fun w ↦ (degree C B w).toNat)] with n hn
  unfold rootPartition
  rw [finsum_eq_sum_of_support_subset _ (s := rootIndices C B n)]
  · refine sum_congr rfl fun s hs ↦ (if_pos ?_).symm
    intro i j h
    simpa [indicesAt,h] using Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hs i) j
  intro s hs
  simp only [Function.mem_support] at hs
  split at hs
  next he =>
    have hd := degree_ge C B s he
    have hh := lt_of_le_of_lt (le_sup (f := fun w ↦ (degree C B w).toNat)
      (Finsupp.mem_support_iff.mpr hs)) hn
    refine Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mpr fun j ↦ ?_
    by_cases h : C i = B j
    · simp [indicesAt,h,he i j h]
    · simp only [indicesAt,if_neg h,mem_range]
      specialize hd i j
      omega
  exact (hs rfl).elim

end Upq.Aq.Pf.Refine
end
