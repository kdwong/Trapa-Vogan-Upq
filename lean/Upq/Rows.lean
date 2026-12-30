import Upq.Distance

/-! # Attaching the two ends of a compact row

When the new rank is at least the sum of the two old ranks, all the
nonnegative entries from the first row and all the nonpositive entries
from the second row occupy disjoint positions. -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

variable {p q r : ℕ}

def leftPlace (h : p ≤ r) (i : Fin p) : Fin r := ⟨i.val, lt_of_lt_of_le i.isLt h⟩

def rightPlace (h : q ≤ r) (j : Fin q) : Fin r := ⟨r - q + j.val, by omega⟩

@[simp] theorem leftPlace_val (h : p ≤ r) (i : Fin p) : (leftPlace h i).val = i.val := rfl
@[simp] theorem rightPlace_val (h : q ≤ r) (j : Fin q) :
    (rightPlace h j).val = r - q + j.val := rfl

def attachEnds (r : ℕ) (u : Fin p → ℝ) (v : Fin q → ℝ) (i : Fin r) : ℝ :=
  if hi : i.val < p then u ⟨i.val, hi⟩
  else if hj : r - q ≤ i.val then v ⟨i.val - (r - q), by omega⟩ else 0

theorem attachEnds_left (h : p + q ≤ r) (u : Fin p → ℝ) (v : Fin q → ℝ) (i : Fin p) :
    attachEnds r u v (leftPlace (by omega) i) = u i := by
  simp [attachEnds]

theorem attachEnds_right (h : p + q ≤ r) (u : Fin p → ℝ) (v : Fin q → ℝ) (j : Fin q) :
    attachEnds r u v (rightPlace (by omega) j) = v j := by
  unfold attachEnds
  rw [dif_neg (by simp only [rightPlace_val]; omega),
      dif_pos (by simp only [rightPlace_val]; omega)]
  congr 1
  ext
  simp

theorem attachEnds_middle (u : Fin p → ℝ) (v : Fin q → ℝ) {i : Fin r}
    (hi : p ≤ i.val) (hj : i.val < r - q) : attachEnds r u v i = 0 := by
  simp [attachEnds, not_lt.mpr hi, not_le.mpr hj]

theorem attachEnds_cases (u : Fin p → ℝ) (v : Fin q → ℝ) (i : Fin r) :
    (∃ j, attachEnds r u v i = u j) ∨ (∃ j, attachEnds r u v i = v j) ∨
      attachEnds r u v i = 0 := by
  unfold attachEnds
  split
  · exact .inl ⟨_, rfl⟩
  · split
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr rfl)

theorem attachEnds_antitone {u : Fin p → ℝ} {v : Fin q → ℝ}
    (hu : Antitone u) (hv : Antitone v) (hu₀ : ∀ i, 0 ≤ u i) (hv₀ : ∀ j, v j ≤ 0) :
    Antitone (attachEnds r u v) := by
  intro i j hij
  unfold attachEnds
  split_ifs
  · exact hu (by omega)
  · omega
  · omega
  · exact (hv₀ _).trans (hu₀ _)
  · exact hv (Nat.sub_le_sub_right hij _)
  · exact hv₀ _
  · exact hu₀ _
  · omega
  · exact le_rfl

theorem sum_attachEnds (h : p + q ≤ r) (u : Fin p → ℝ) (v : Fin q → ℝ)
    (F : Fin r → ℝ → ℝ) (hF : ∀ i, F i 0 = 0) :
    ∑ i, F i (attachEnds r u v i) =
      (∑ i, F (leftPlace (by omega) i) (u i)) +
      ∑ j, F (rightPlace (by omega) j) (v j) := by
  let l : Fin p → Fin r := leftPlace (by omega)
  let d : Fin q → Fin r := rightPlace (by omega)
  let f := fun i ↦ F i (attachEnds r u v i)
  have hl : Function.Injective l := by
    intro i j hij
    exact Fin.ext (congrArg (@Fin.val r) hij)
  have hd : Function.Injective d := by
    intro i j hij
    have := congrArg Fin.val hij
    simp only [d, rightPlace_val] at this
    omega
  have hld : Disjoint (univ.image l) (univ.image d) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨b, _, hb⟩ := mem_image.mp hj
    have := congrArg Fin.val hb
    simp only [l, d, leftPlace_val, rightPlace_val] at this
    omega
  have hs : ∑ i ∈ univ.image l ∪ univ.image d, f i = ∑ i, f i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hi₁ : p ≤ i.val := by
      by_contra! h'
      exact hi (mem_union_left _ (mem_image.mpr ⟨⟨_, h'⟩, mem_univ _, rfl⟩))
    have hi₂ : i.val < r - q := by
      by_contra! h'
      apply hi
      apply mem_union_right
      refine mem_image.mpr ⟨⟨i.val - (r - q), by omega⟩, mem_univ _, ?_⟩
      apply Fin.ext
      simp only [d, rightPlace_val]
      omega
    dsimp only [f]
    rw [attachEnds_middle u v hi₁ hi₂, hF]
  rw [sum_union hld, sum_image hl.injOn, sum_image hd.injOn] at hs
  simpa only [f, l, d, attachEnds_left h, attachEnds_right h] using hs.symm

end Upq
