import AlgebraicFPP.BalancedTriangular

/-! The two gap conditions and the strict sign of the norm factor. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- An exponent immediately above a gap. The same condition includes
the minimum when every exponent is strictly larger than one half. -/
structure Boundary (x : ι → ℝ) (i : ι) : Prop where
  half : 1/2 < x i
  nonneg : ∀ j, 0 ≤ x j
  add : ∀ j, 1 < x i + x j
  gap : ∀ j, x i ≤ x j ∨ x j + 1 < x i

theorem boundary_minimum [Nonempty ι] {x : ι → ℝ} (h : ∀ i, 1/2 < x i) :
    ∃ i, Boundary x i := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ x univ_nonempty
  exact ⟨i,h i,fun j ↦ by linarith [h j],fun j ↦ by linarith [h i,h j],
    fun j ↦ Or.inl (hi j (mem_univ _))⟩

theorem boundary_gap {x : ι → ℝ} (hn : ∀ j, 0 ≤ x j)
    {S : Finset ι} (hs : S.Nonempty) (hu : ∀ i ∈ S, 1 < x i)
    (hg : ∀ i ∈ S, ∀ j ∉ S, 1 < x i - x j) :
    ∃ i ∈ S, Boundary x i := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image S x hs
  refine ⟨i,hi,by linarith [hu i hi],hn,fun j ↦ by linarith [hu i hi,hn j],fun j ↦ ?_⟩
  by_cases hj : j ∈ S
  · exact Or.inl (hmin j hj)
  · exact Or.inr (by linarith [hg i hi j hj])

variable {x : ι → ℝ} {i : ι}

theorem Boundary.numerator_ne (h : Boundary x i) : numerator x (x i) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rcases h.gap j with h' | h' <;> linarith

theorem Boundary.delta_ne (h : Boundary x i) : delta x (1 - x i) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ ↦ ?_
  linarith [h.add j]

theorem delta_at (x : ι → ℝ) (i : ι) : delta x (x i) = 0 :=
  prod_eq_zero (mem_univ i) (sub_self _)

/-- The product of the remaining factors in the first-level norm. -/
def factor (y u : ℝ) : ℝ :=
  ((y - u) * (1 - y - u - 1)) / ((y - u - 1) * (1 - y - u))

def weight (x : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, factor (x i) (x j)

theorem Boundary.weight_nonneg (h : Boundary x i) : 0 ≤ weight x i := by
  refine prod_nonneg fun j _ ↦ ?_
  unfold factor
  rcases h.gap j with hj | hj
  · exact div_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [h.add j]))
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [h.add j]))
  · exact div_nonneg_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [h.add j]))
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [h.add j]))

theorem Boundary.weight_le (h : Boundary x i) (hy : x i ≤ 1) : weight x i ≤ 1 := by
  apply prod_le_one
  · intro j hj
    unfold factor
    have hl : x i ≤ x j := (h.gap j).resolve_right (by linarith [h.nonneg j])
    exact div_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [h.add j]))
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [h.add j]))
  · intro j hj
    unfold factor
    have hl : x i ≤ x j := (h.gap j).resolve_right (by linarith [h.nonneg j])
    have hp : 0 < (x i - x j - 1) * (1 - x i - x j) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith [h.add j])
    exact (div_le_one hp).mpr (by linarith [h.half])

theorem Boundary.sign {a : ℝ} (h : Boundary x i) (ha : 0 ≤ a) (ha' : a < x i) :
    0 < x i - a + (x i + a - 1) * (2 * x i * weight x i) := by
  by_cases hs : 0 ≤ x i + a - 1
  · have hp := mul_nonneg hs (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.nonneg i)) h.weight_nonneg)
    exact add_pos_of_pos_of_nonneg (by linarith [h.half]) hp
  · have he := mul_le_mul_of_nonpos_left (h.weight_le (by linarith))
      (show (x i + a - 1) * (2 * x i) ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs)
          (mul_nonneg (by norm_num) (h.nonneg i)))
    have hp : 0 < (2 * x i - 1) * (x i + a) :=
      mul_pos (by linarith [h.half]) (by linarith [h.half])
    linarith only [he,hp]

end BalancedTrace

end ClassicalFPP
