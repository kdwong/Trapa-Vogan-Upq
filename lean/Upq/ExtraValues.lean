import Upq.ExtraPolynomial

/-! # Identification of the two actions on the polynomial weight space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Order

variable {v : ℤ} {hl : L.Rational}
    (h : Fusion (A.restricted (hl.power (d+1))) (L.signedSwap A.γ 1) (A.family hl (v+1) 1))
    (w : Fusion.Fixed (Fusion.tail (L.signedSwap (d := d+1) A.γ 1)))
include h


theorem extra_C (t : ℝ) :
    (h.C t w).val.val = A.P (L.power d) ((↑(v+1:ℤ):ℝ) + -t) w.val.val := by
  change (A.family hl (v+1) 1 0 (-t) w.val).val = _
  rw [family_val,one_mul,position_first]

theorem extra_R : (h.R w).val.val = L.transferSum d w.val.val :=
  transfer_val w.val

theorem extra_T :
    (h.T w).val.val = A.extendedP L v (2*v) d w.val.val := by
  rw [Fusion.T,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
    Module.End.mul_apply,Submodule.coe_add,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,extra_C,extra_C,h.Z_apply]
  rw [Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    neg_neg,show ((↑(v+1:ℤ):ℝ) + -1) = v by push_cast; ring,map_sub,map_smul,
    extended_apply,← extra_R h w,← translated_difference v (h.R w).val.property,smul_sub]
  abel

theorem extra_T_mem :
    A.extendedP L v (2*v) d w.val.val ∈ L.tailWeight d A.γ := by
  rw [← extra_T h w]
  exact tail_fixed.mp (h.T w).property

theorem extra_value (x : Row) (hv : v = x.v) :
    (h.T w + ((x.diameter:ℝ):ℂ) • h.R w).val.val = A.extendedP L x.v x.γ d w.val.val := by
  rw [Submodule.coe_add,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    extra_T h,extra_R h,Complex.ofReal_intCast,hv,extended_shift]

end Order
end Upq.Angular
