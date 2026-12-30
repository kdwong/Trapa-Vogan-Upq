import Upq.SlopeBound
import Upq.WeightForm

/-! # The derivative on the first auxiliary multiplicities -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Order
variable (A) (L)
def quadraticForm (z : ℝ) (x : L.Bundle) : ℝ := (⟪A.H L.defining (A.P L z x),x⟫_ℂ).re

variable {L}
theorem form_difference {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ) (z t : ℝ) :
    A.quadraticForm L z x - A.quadraticForm L t x =
      (z-t) * (⟪A.H L.defining (L.slope (z+t) x),x⟫_ℂ).re := by
  rw [quadraticForm,quadraticForm,← Complex.sub_re,← inner_sub_left,← map_sub,
    A.difference hx,map_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]

end Order
namespace Opposition
variable {b : ℤ} (ht : tests D) (ha : A.Presents D) (hb : AtMost b D)
    (hd : Subtract A.γ δ) (hl : L.Simple δ)
include ht ha hb hd hl

theorem slope_positive {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (hn : A.H L.defining x ≠ 0) {c : ℝ} (hc : (b : ℝ) + 1 < c) :
    0 < (⟪A.H L.defining (L.slope c x),x⟫_ℂ).re := by
  have hp := first_auxiliary ht ha hd hl
  have hr : 0 < (⟪A.H L.defining x,x⟫_ℂ).re :=
    lt_of_le_of_ne (hp x hx) fun he ↦ hn (hp.null ha hl.rational.defining hx he.symm)
  exact lt_of_lt_of_le (mul_pos (by linarith : 0 < c-b-1) hr) (slope_bound ht ha hb hd hl hx c)

theorem strict_increase {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (hn : A.H L.defining x ≠ 0) {z t : ℝ} (hzt : t < z) (hc : (b : ℝ) + 1 < z+t) :
    A.quadraticForm L t x < A.quadraticForm L z x := by
  rw [← sub_pos,A.form_difference hx]
  exact mul_pos (sub_pos.mpr hzt) (slope_positive ht ha hb hd hl hx hn hc)

end Opposition
end Upq.Angular
