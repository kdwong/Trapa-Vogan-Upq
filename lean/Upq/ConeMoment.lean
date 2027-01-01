import Upq.ConeCompact

/-! # The two sums of squares on a line fixed by the residual unitary group -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open Upq.Compact.Split
variable {X : Fin (d+1) → Fin (d+1) → End ℂ V} {B : Metric V}
  {S T : Submodule ℂ V} {m z a : ℂ}

variable {f : V →ₗ[ℂ] ℂ}

/-- The functional is invariant under the unitary group on all but
the distinguished first coordinate. -/
def Fixed (X : Fin (d+1) → Fin (d+1) → End ℂ V) (f : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ i j : Fin d, ∀ x, f (X i.succ j.succ x) = 0

namespace Fixed
variable (hf : Fixed X f)
include hf

theorem axis (h : Scalar X S m z) {v : V} (hv : v ∈ S) :
    f (X 0 0 v) = m * f v := by
  have he := congrArg f (h v hv).1
  simpa only [tr_apply,Fin.sum_univ_succ,map_add,map_sum,hf _ _,sum_const_zero,
    add_zero,map_smul,smul_eq_mul] using he

theorem radial (hc : CompactAction X B) (h : Scalar X S m z) {v : V} (hv : v ∈ S)
    (i : Fin d) :
    f (X 0 i.succ (X i.succ 0 v)) = m * f v + f (X i.succ 0 (X 0 i.succ v)) := by
  have e := congrArg f (hc.bracket 0 i.succ i.succ 0 v)
  rw [if_pos rfl,if_pos rfl,map_sub,map_sub,hf.axis h hv,hf i i,sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

theorem moment (hc : CompactAction X B) (hs : Stable X S) (h : Scalar X S m z)
    {v : V} (hv : v ∈ S) :
    2 * (∑ i : Fin d, f (X i.succ 0 (X 0 i.succ v))) = (z - m^2 - d*m) * f v := by
  have hz := congrArg f (h v hv).2
  rw [quad_apply,map_sum,Fin.sum_univ_succ] at hz
  simp only [map_sum,map_add,Fin.sum_univ_succ,hf.axis h (hs 0 0 _ hv),hf.axis h hv,hf.radial hc h hv,
    hf _ _,sum_const_zero,add_zero,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    map_smul,smul_eq_mul] at hz
  linear_combination hz

theorem opposite (hc : CompactAction X B) (hs : Stable X S) (h : Scalar X S m z)
    {v : V} (hv : v ∈ S) :
    2 * (∑ i : Fin d, f (X 0 i.succ (X i.succ 0 v))) = (z - m^2 + d*m) * f v := by
  simp only [hf.radial hc h hv,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination hf.moment hc hs h hv

end Fixed
end Upq.Angular.Cone
end
