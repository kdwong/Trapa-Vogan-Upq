import Upq.EndpointMoments
import Upq.MomentTransfer
import Upq.CyclicWeight

/-! # Passing to the shorter list before the sign of its form is known -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order

theorem compatible_P (ha : A.Presents D) (hl : L.Rational) (z : ℝ) :
    Hermitian.Compatible (L.defining.weight A.γ) (A.H L.defining * A.P L z) (A.P L z) :=
  fun _ hp _ hq ↦ polynomial_adjoint ha hl (A.P_weight hl z hp) hq z

theorem compatible_increment (ha : A.Presents D) (hl : L.Rational) (b a : ℤ) :
    Hermitian.Compatible (L.defining.weight A.γ)
      (A.H L.defining * A.P L (a+1)) (A.increment L b a) := by
  intro p hp q hq
  unfold increment
  rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    Module.End.one_apply,Module.End.one_apply,map_sub,map_smul,inner_sub_left,
    inner_sub_right,inner_smul_left,inner_smul_right,compatible_P ha hl _ _ hp _ hq]
  rw [map_sub,map_mul,map_ofNat,map_intCast,map_intCast]

theorem endpoint_transfer {x : Row} {k : Fin (n+1)} {R : Rows}
    (F : L.HeadFace M x.γ) (hl : L.Rational) (hm : M.Rational)
    (ha : A.Presents D) (hs : (A.prepend x k).Presents R) (hb : AtMost x.γ D)
    {a : ℤ} (he : x.u = a ∧ x.v = x.γ-a ∨ x.u = x.γ-a ∧ x.v = a)
    (h : (A.prepend x k).PolyNonnegative M a) :
    A.PolyNonnegative L (a+1) := by
  have hb' (i) : A.γ i ≤ x.γ := hb (A.row i) (ha.1 ▸ A.mem_rows i)
  have hc : Hermitian.Generates (L.defining.weight A.γ) (L.K x.γ) (A.increment L x.γ a) :=
    cyclic_shift ha hb hl (a+1) (2*(a:ℂ)-x.γ)
  refine Hermitian.moment_transfer (F := F.lift) (S := L.defining.weight A.γ)
    (T := M.defining.weight (A.prepend x k).γ) (A := A.H L.defining * A.P L (a+1))
    (B := (A.prepend x k).H M.defining * (A.prepend x k).P M a) (Q := (A.prepend x k).P M a)
    hc (fun _ ↦ increment_weight hl x.γ a)
    (fun _ ↦ (A.prepend x k).P_weight hm a) (fun _ hv ↦ Space.K_weight hl hv _)
    (fun _ ↦ lift_weight hl hm x k F) (compatible_increment ha hl _ _)
    (compatible_P hs hm _) ?_ h
  intro m p hp q hq
  have hh := endpoint_moments F hl hm hs hb' ha hp hq he m
  rw [pow_succ',Module.End.mul_apply] at hh
  exact hh.symm

end Order
end Upq.Angular
