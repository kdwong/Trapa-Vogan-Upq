import Upq.PartialSums

/-! # The dominance order and initial sums -/

noncomputable section
open Finset
namespace Upq

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The difference x−y is a sum with nonnegative integer coefficients
of roots eᵢ−eⱼ for which R i j holds. -/
def RootOrder (R : ι → ι → Prop) (x y : ι → ℝ) : Prop :=
  ∃ c : ι → ι → ℕ, (∀ i j, c i j ≠ 0 → R i j) ∧
    ∀ i, x i = y i + (∑ j, (c i j : ℝ)) - ∑ j, (c j i : ℝ)

theorem RootOrder.sum_le {R : ι → ι → Prop} {x y : ι → ℝ} (h : RootOrder R x y)
    (S : Finset ι) (hs : ∀ i j, R i j → j ∈ S → i ∈ S) :
    ∑ i ∈ S, y i ≤ ∑ i ∈ S, x i := by
  classical
  obtain ⟨c, hc, he⟩ := h
  have h₁ : ∑ i ∈ S, ∑ j, (c j i : ℝ) ≤ ∑ i ∈ S, ∑ j, (c i j : ℝ) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, (c j i : ℝ) := by
        apply sum_congr rfl
        intro i hi
        symm
        apply sum_subset (subset_univ S)
        intro j _ hj
        have hji : c j i = 0 := by_contra fun hn ↦ hj (hs j i (hc j i hn) hi)
        rw [hji, Nat.cast_zero]
      _ = ∑ i ∈ S, ∑ j ∈ S, (c i j : ℝ) := sum_comm
      _ ≤ _ := sum_le_sum fun _ _ ↦
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
  rw [sum_congr (s₁ := S) rfl (fun i _ ↦ he i), sum_sub_distrib, sum_add_distrib]
  linarith

/-- Rearrangement of a dominant row by a Weyl permutation cannot increase
a partial sum. The colors distinguish the compact factors. -/
theorem dominant_perm_sum_le {κ : Type*} (color : ι → κ) (S : Finset ι)
    (x : ι → ℝ) (w : Equiv.Perm ι) (hw : ∀ i, color (w i) = color i)
    (hx : ∀ i j, color i = color j → i ∈ S → j ∉ S → x j ≤ x i) :
    ∑ i ∈ S, x (w i) ≤ ∑ i ∈ S, x i := by
  classical
  have threshold (k : κ) : ∃ b : ℝ, ∀ i, color i = k →
      (i ∈ S → b ≤ x i) ∧ (i ∉ S → x i ≤ b) := by
    let T := univ.filter fun i ↦ color i = k ∧ i ∉ S
    by_cases hT : T.Nonempty
    · obtain ⟨j,hj,hm⟩ := exists_max_image T x hT
      obtain ⟨_,hc,hs⟩ := mem_filter.mp hj
      exact ⟨x j, fun i hi ↦ ⟨fun h ↦ hx i j (hi.trans hc.symm) h hs,
        fun h ↦ hm i (mem_filter.mpr ⟨mem_univ _,hi,h⟩)⟩⟩
    · obtain ⟨b,hb⟩ := Finite.exists_ge x
      exact ⟨b, fun i hi ↦ ⟨fun _ ↦ hb i,
        fun h ↦ False.elim (hT ⟨i, mem_filter.mpr ⟨mem_univ _,hi,h⟩⟩)⟩⟩
  choose b hb using threshold
  let y := fun i ↦ x i - b (color i)
  have h (i : ι) : (if i ∈ S then y (w i) else 0) ≤ (if w i ∈ S then y (w i) else 0) := by
    split_ifs with hi hj hj
    · exact le_rfl
    · exact sub_nonpos.mpr ((hb _ (w i) rfl).2 hj)
    · exact sub_nonneg.mpr ((hb _ (w i) rfl).1 hj)
    · exact le_rfl
  have hh := sum_le_sum (s := univ) (fun i _ ↦ h i)
  rw [Equiv.sum_comp w (fun i ↦ if i ∈ S then y i else 0), sum_ite_mem, sum_ite_mem,
    univ_inter] at hh
  simp only [y, hw, sum_sub_distrib] at hh
  linarith

end Upq
