import Upq.HeadTriangles
import Upq.PowersPairing

/-! # The powers of the signed polynomial at the prescribed endpoint -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
variable {b a : ℤ} {p q : L.Bundle}

def increment (A : Order n) (L : Space n) (b a : ℤ) : Module.End ℂ L.Bundle :=
  A.P L (a+1) - (2*(a:ℂ)-b) • 1

theorem increment_eq (hq : q ∈ L.defining.weight A.γ) (b a : ℤ) :
    A.increment L b a q = A.P L a q + L.K b q := by
  have h := A.difference hq (a+1) a
  rw [L.slope_apply,add_sub_cancel_left,Complex.ofReal_one,one_smul] at h
  rw [increment,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    sub_eq_iff_eq_add.mp h,L.K_apply]
  push_cast
  module

theorem increment_weight (hl : L.Rational) (b a : ℤ) {q : L.Bundle}
    (hq : q ∈ L.defining.weight A.γ) :
    A.increment L b a q ∈ L.defining.weight A.γ := by
  rw [increment_eq hq]
  exact Submodule.add_mem _ (A.P_weight hl _ hq) (Space.K_weight hl hq _)

theorem increment_comm (A : Order n) (b a : ℤ) (q : L.Bundle) :
    A.increment L b a (A.P L (a+1) q) = A.P L (a+1) (A.increment L b a q) := by
  simp only [increment,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_sub,map_smul]

variable (x : Row) (F : L.HeadFace M b) (hm : M.Rational)
include hm

theorem endpoint_action (p : L.Bundle) (hq : q ∈ L.defining.weight A.γ) (a : ℤ) :
    A.frontP x a (b-a) 0 M a (F.pair p q) =
      F.pair 0 (A.increment L b a q - (2*(a:ℂ)-b) • L.K b p) := by
  rw [A.head_action x F hm,Complex.ofReal_intCast,sub_self,zero_smul,map_sub,map_smul,
    Int.cast_sub,increment_eq hq]
  congr 1
  module

theorem endpoint_powers (hl : L.Rational) (hp : p ∈ L.defining.weight A.γ) (a : ℤ) (m : ℕ) :
    (A.frontP x a (b-a) 0 M a ^ (m+1)) (F.lift p) =
      F.pair 0 (-(A.P L (a+1) ((A.increment L b a ^ m) (L.K b p)))) := by
  have hk := Space.K_weight hl hp b
  induction m with
  | zero =>
    rw [pow_one,pow_zero,Module.End.one_apply,F.lift_apply,
      endpoint_action x F hm _ (Submodule.neg_mem _ hk),map_neg,increment,
      LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]
    congr 1
    abel
  | succ m ih =>
    have hw := Hermitian.powers_mem (fun _ ↦ increment_weight hl b a (A := A)) hk m
    rw [pow_succ' _ (m+1),Module.End.mul_apply,ih,
      endpoint_action x F hm _ (Submodule.neg_mem _ (A.P_weight hl _ hw)),map_neg,
      map_zero,smul_zero,sub_zero,increment_comm,pow_succ',Module.End.mul_apply]

end Order
end Upq.Angular
