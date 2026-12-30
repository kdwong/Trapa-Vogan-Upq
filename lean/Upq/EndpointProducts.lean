import Upq.EndpointCounts
import Upq.UnitDirections

/-! # Zeros of the product of the endpoint factors, counted with repetition -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Multiset

def endpoints (D : Rows) : Multiset ℤ := D.map Row.u + D.map Row.v

def characteristic (E : Multiset ℤ) (z : ℝ) : ℝ := (E.map fun k : ℤ ↦ z-k).prod

def residual (E : Multiset ℤ) (s : ℤ) (r : ℝ) : ℝ :=
  (E.map fun k ↦ if s = k then 1 else (s:ℝ) + r - k).prod

theorem count_endpoints (D : Rows) (s : ℤ) : (endpoints D).count s = occurrences D s :=
  count_add _ _ _

theorem factor_endpoints (E : Multiset ℤ) (s : ℤ) (r : ℝ) :
    characteristic E (s+r) = r ^ E.count s * residual E s r := by
  induction E using Multiset.induction_on with
  | empty => simp [characteristic,residual]
  | cons k E ih =>
    simp only [characteristic,residual,map_cons,prod_cons,count_cons] at ih ⊢
    rw [ih,pow_add]
    split
    · subst k
      ring
    · ring

theorem residual_regular (E : Multiset ℤ) (s : ℤ) :
    Continuous (residual E s) ∧ residual E s 0 ≠ 0 := by
  induction E using Multiset.induction_on with
  | empty =>
    rw [show residual 0 s = fun _ ↦ 1 by ext; simp [residual]]
    exact ⟨continuous_const,one_ne_zero⟩
  | cons k E ih =>
    have eq : residual (k ::ₘ E) s =
        fun r ↦ (if s = k then 1 else (s:ℝ) + r - k) * residual E s r := by
      ext
      simp only [residual,map_cons,prod_cons]
    rw [eq]
    by_cases h : s = k
    · simpa [h] using ih
    simp only [if_neg h,add_zero]
    exact ⟨((continuous_const.add continuous_id).sub continuous_const).mul ih.1,
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) ih.2⟩

def ratio (D : Rows) (z : ℝ) : ℝ :=
  characteristic (endpoints D) (z-1) / characteristic (endpoints D) z

theorem ratio_factor (D : Rows) (s : ℤ) (r : ℝ) :
    ratio D (s+r) = (r ^ occurrences D (s-1) * residual (endpoints D) (s-1) r) /
      (r ^ occurrences D s * residual (endpoints D) s r) := by
  rw [ratio,show (s:ℝ)+r-1 = ((s-1:ℤ):ℝ)+r by push_cast; ring,factor_endpoints,
    factor_endpoints,count_endpoints,count_endpoints]

end Upq.Angular
