import Upq.ExtraValues

/-! # Two vanishing conditions for the lower endpoint -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Order

def twoZeros (A : Order n) (L : Space n) (v : ℤ) (d : ℕ) (w : (L.power (d+1)).V) : Prop :=
  w ∈ L.tailWeight d A.γ ∧
  A.extendedP L v (2*v) d w ∈ L.tailWeight d A.γ ∧
  A.H (L.power (d+1)) (A.shorter L (v+1:ℤ) d (A.extendedP L v (2*v) d w)) = 0 ∧
  A.H (L.power (d+1)) (A.fused L (v+1:ℤ) 1 (d+1) (L.transferSum d w)) = 0

variable {v : ℤ} {hl : L.Rational}
    (h : Fusion (A.restricted (hl.power (d+1))) (L.signedSwap A.γ 1) (A.family hl (v+1) 1))
    (w : Fusion.Fixed (Fusion.tail (L.signedSwap (d := d+1) A.γ 1)))
include h


theorem transfer_mem :
    L.transferSum d w.val.val ∈ L.symWeight (d+1) A.γ := by
  rw [← transfer_val]
  refine ⟨Subtype.property _,fun i j hij ↦ ?_⟩
  have he := congrArg Subtype.val (h.symmetrize_fixed w.property i j hij)
  rw [signed_val] at he
  exact he

theorem two_zeros_val
    (hs : A.restricted (hl.power (d+1)) (Fusion.laterProduct (A.family hl (v+1) 1)
      (h.T w).val) = 0)
    (hr : A.restricted (hl.power (d+1)) (Fusion.products (A.family hl (v+1) 1)
      (Fusion.symmetrize (L.signedSwap A.γ 1) w.val)) = 0) :
    A.twoZeros L v d w.val.val := by
  refine ⟨tail_fixed.mp w.property,extra_T_mem h w,?_,?_⟩
  · have he := congrArg Subtype.val hs
    change A.H (L.power (d+1)) (Fusion.laterProduct (A.family hl (v+1) 1) (h.T w).val).val = 0 at he
    rw [shorter_val,extra_T h] at he
    exact he
  · have he := congrArg Subtype.val hr
    change A.H (L.power (d+1)) (Fusion.products (A.family hl (v+1) 1)
      (Fusion.symmetrize (L.signedSwap A.γ 1) w.val)).val = 0 at he
    rw [products_val,transfer_val] at he
    exact he

theorem two_zeros_of_shorter
    (hs : A.H (L.power (d+1)) (A.shorter L (v+1:ℤ) d w.val.val) = 0) :
    A.twoZeros L v d w.val.val := by
  have he : A.restricted (hl.power (d+1)) (h.S w).val = 0 := by
    apply Subtype.ext
    change A.H (L.power (d+1)) (Fusion.laterProduct (A.family hl (v+1) 1) w.val).val = 0
    rw [shorter_val,hs]
  have hz : (compress (Fusion.Fixed (Fusion.tail (L.signedSwap (d := d+1) A.γ 1))) (A.restricted (hl.power (d+1))) * h.S) w = 0 := by
    rw [Module.End.mul_apply,compress,comp_apply,comp_apply,Submodule.subtype_apply,he,map_zero]
  have hp := A.extra_regular (d := d) hl (v+1)
  have hh := h.extra_zero hp (adjoint_radical h.later_positive.1 (h.sum_positive hp).1 hz)
  exact two_zeros_val h w hh.1 hh.2

end Order
end Upq.Angular
