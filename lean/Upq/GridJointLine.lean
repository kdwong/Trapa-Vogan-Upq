import Upq.GridRegular

/-! # The two compact weights on the joint highest line -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

variable (hr : p+q ≤ r) (hs : p+q ≤ s)

variable {a b : ℤ} {Q : Shape p q}

include hr hs in
theorem joint_weights (a b : ℤ) (Q : Shape p q)
    (hk : lowest p q (Q.target r s) ≠ ⊥) :
    Split.JointLine (plus p q r s a b) (minus p q r s)
      (lowest p q (Q.target r s)) (translate a b Q.pos) Q.neg := by
  refine ⟨hk,(aeval (point hr hs)).toLinearMap,?_⟩
  intro μ ν f hf hu hv hn
  have he := (regular hr hs Q.fits hf hu hv).nonzero hn
  have hc {x y : ℝ} (h : eval (point hr hs) ((x:ℂ) • f) =
      eval (point hr hs) ((y:ℂ) • f)) : x = y := by
    simp only [MvPolynomial.smul_eq_C_mul,map_mul,eval_C] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ he h)
  refine ⟨Subtype.ext (entry_injective (funext fun i ↦ ?_)),
    Subtype.ext (entry_injective (funext fun i ↦ ?_)),?_⟩
  · have H := (first_pos hr hs i i f).trans (col_pos hr hs i i rfl f).symm
    rw [upper_first hu i i (by cases i <;> exact le_rfl),
      hf.2 _ _ (pos_order hr hs (i := i) (by cases i <;> exact le_rfl)),
      if_pos rfl,if_pos rfl,offset,Q.target_pos] at H
    rw [translate_entry]
    exact sub_eq_iff_eq_add.mp (hc H)
  · have H := col_neg hr hs i i rfl f
    rw [← first_neg,← map_neg,← minus_apply,hv i i (by cases i <;> exact le_rfl),
      hf.2 _ _ (neg_order hr hs (i := i) (by cases i <;> exact le_rfl)),
      if_pos rfl,if_pos rfl,offset,Q.target_neg] at H
    exact (hc H).symm
  · change aeval (point hr hs) f ≠ 0
    rwa [aeval_eq_eval]

end Upq.Oscillator.Grid
end
