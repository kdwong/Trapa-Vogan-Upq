import AlgebraicFPP.BalancedTransitionTrace

/-! Strict negativity on the two-row cyclic subspace. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

variable {x : ι → ℝ} {i : ι} {a : ℝ}

theorem Boundary.iterated_total (h : Boundary x i) {v w : ι → ℝ}
    (hv : equation x a (x i) v = 1) (hw : equation x a (x i) w = v) :
    (2 * x i - 1) * (x i - a)^2 * total w = 2 * x i * weight x i - 1 := by
  have e := row_column x w a (x i)
  rw [hw,delta_at,zero_mul,zero_sub] at e
  have he := congrArg (row x (x i)) (column_difference x v a (x i))
  rw [map_sub,map_smul,smul_eq_mul] at he
  apply mul_right_cancel₀ h.numerator_ne
  linear_combination
    -(x i - a) * he + (2 * x i - 1) * (x i - a) * e +
      h.column_row hv - h.complementary_row hv

/-- The normalized first-level value is strictly negative, including the
case in which the distinguished exponent occurs more than once. -/
theorem Boundary.negative (h : Boundary x i) (ha : 0 ≤ a) (ha' : a < x i)
    {v w : ι → ℝ} (hv : equation x a (x i) v = 1) (hw : equation x a (x i) w = v) :
    total v - (x i - a) * (x i + a - 1) * total w < 0 := by
  have hp : 0 < (2 * x i - 1) * (x i - a) :=
    mul_pos (by linarith [h.half]) (by linarith [h.half])
  have he : (2 * x i - 1) * (x i - a) *
        (total v - (x i - a) * (x i + a - 1) * total w) =
      -(x i - a + (x i + a - 1) * (2 * x i * weight x i)) := by
    linear_combination
      (2 * x i - 1) * h.total_solution hv - (x i + a - 1) * h.iterated_total hv hw
  have hn := he.trans_lt (neg_neg_of_pos (h.sign ha ha'))
  exact neg_of_mul_neg_right hn hp.le

/-- Both solutions can be taken in the cyclic subspace of the original
lowest type, even if some complementary constituents are absent. -/
theorem Boundary.negative_in_subspace (h : Boundary x i) (ha : 0 ≤ a) (ha' : a < x i)
    (S : Submodule ℝ (ι → ℝ)) (hs : ∀ u ∈ S, step x a u ∈ S)
    (h₁ : (1 : ι → ℝ) ∈ S) :
    ∃ v ∈ S, ∃ w ∈ S, equation x a (x i) v = 1 ∧ equation x a (x i) w = v ∧
      total v - (x i - a) * (x i + a - 1) * total w < 0 := by
  obtain ⟨v,hv,ev⟩ := h.solve ha' S hs 1 h₁
  obtain ⟨w,hw,ew⟩ := h.solve ha' S hs v hv
  exact ⟨v,hv,w,hw,ev,ew,h.negative ha ha' ev ew⟩

end BalancedTrace

end ClassicalFPP
