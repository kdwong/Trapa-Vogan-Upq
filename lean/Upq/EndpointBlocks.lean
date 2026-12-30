import Upq.TailBlocks
import Upq.ExtraPolynomial

/-! # Equation (73) on the full tensor spaces -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Order

theorem same_old (A : Order n) (x : Row) {y z : M.Bundle}
    (he : M.remainder 0 y = M.remainder 0 z) :
    (A.prepend x 0).P M x.v y = (A.prepend x 0).P M x.v z := by
  have hh (w : M.Bundle) := A.front_blocks M A.upperEnd A.lowerEnd x.u x.v x x.v w
  have h₁ := hh y
  have h₂ := hh z
  simp only [marked_P,Complex.ofReal_intCast,sub_self,zero_smul,he] at h₁ h₂
  exact M.separate 0 (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)

variable (F : L.HeadMap M b) (hm : M.Rational) (hf : b = x.γ + d)
include hf

theorem endpoint_blocks (A : Order n) (w : (L.power (d+1)).V) :
    (A.prepend x 0).P M x.v (F.tailLift hm d w) =
      (x.diameter:ℂ) • M.insertAt 0 (F.layer.φ hm (d+1) w) +
        F.tailLift hm d (A.extendedP L x.v x.γ d w) := by
  have hh := A.front_blocks M A.upperEnd A.lowerEnd x.u x.v x x.v (F.tailLift hm d w)
  simp only [marked_P,Complex.ofReal_intCast,sub_self,zero_smul,zero_sub,oriented_P,map_neg,
    sub_neg_eq_add,F.tail_contract hm,F.tail_expand hm,F.tail_polynomial hm] at hh
  apply M.separate 0
  · rw [hh.1,map_add,map_smul,M.insert_apply,if_pos rfl,F.tail_zero hm,add_zero,Row.diameter,
      Int.cast_sub,smul_neg,← neg_smul,neg_sub]
  · have hi (z : M.V) : M.remainder 0 (M.insertAt 0 z) = 0 := by
      apply (M.omitAt 0).bundle_ext
      intro i
      rw [M.remainder_apply,Fin.zero_succAbove,M.insert_apply,if_neg (Fin.succ_ne_zero _).symm,
        map_zero]
    rw [hh.2,map_add,map_smul,hi,smul_zero,zero_add,extended_apply,← hf,map_add,map_add]

theorem endpoint_decomposition (A : Order n) (w : (L.power (d+1)).V) :
    (A.prepend x 0).P M x.v (F.tailLift hm d w) =
      (x.diameter:ℂ) • F.upper.layer.φ hm.defining (d+1) w +
        F.tailLift hm d (A.extendedP L x.v (2*x.v) d w) := by
  rw [endpoint_blocks F hm hf,F.upper_φ hm,smul_add,← A.extended_shift L x w,map_add,map_smul]
  abel

end Order
end Upq.Angular
