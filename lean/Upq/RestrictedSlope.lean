import Upq.UpperPoint

/-! # The linear coefficient at a prescribed point -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}

namespace Order

def derivative (A : Order n) (hl : L.Rational) (t : ℝ) :
    Module.End ℂ (L.defining.weight A.γ) :=
  A.restrictedP hl (t+1) - A.restrictedP hl t - A.restricted hl.defining

theorem derivative_apply (A : Order n) (hl : L.Rational) (t : ℝ)
    (x : L.defining.weight A.γ) :
    (A.derivative hl t x).val = A.H L.defining (L.slope (2*t) x.val) := by
  change A.H L.defining (A.P L (t+1) x.val) - A.H L.defining (A.P L t x.val) -
    A.H L.defining x.val = _
  rw [← map_sub,← map_sub,A.difference x.property,add_sub_cancel_left,Complex.ofReal_one,
    one_smul,Space.slope_apply,Space.slope_apply]
  congr 1
  push_cast
  module

theorem restricted_kernel (ha : A.Presents D) (hl : L.Rational) (t : ℝ) :
    ker (A.restricted hl.defining) ≤ ker (A.restrictedP hl t) :=
  fun x hx ↦ Subtype.ext (polynomial_radical ha hl x.property (congrArg Subtype.val hx) _)

theorem derivative_kernel (ha : A.Presents D) (hl : L.Rational) (t : ℝ) :
    ker (A.restricted hl.defining) ≤ ker (A.derivative hl t) := by
  intro x hx
  rw [mem_ker,derivative,LinearMap.sub_apply,LinearMap.sub_apply,
    show A.restrictedP hl (t+1) x = 0 from restricted_kernel ha hl _ hx,
    show A.restrictedP hl t x = 0 from restricted_kernel ha hl _ hx,
    show A.restricted hl.defining x = 0 from hx,sub_zero,sub_zero]

theorem restricted_taylor (A : Order n) (hl : L.Rational) (t r : ℝ)
    (x : L.defining.weight A.γ) :
    A.restrictedP hl t x + (r : ℂ) • A.derivative hl t x +
      (r : ℂ)^2 • A.restricted hl.defining x = A.restrictedP hl (t+r) x := by
  rw [restrictedP_expand,add_zero,derivative,LinearMap.sub_apply,LinearMap.sub_apply]
  abel

end Order
end Upq.Angular
