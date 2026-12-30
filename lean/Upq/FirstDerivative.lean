import Upq.UpperPencil
import Upq.LeadingPositive
import Mathlib.Tactic.LinearCombination

/-! # Positivity at and above the upper endpoint -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L : Space n} {D : Rows} {x : Row}

/-- The increment between the two inner shifts of an interval. -/
theorem inner_shift (x : Row) (hl : L.Rational) (p : L.defining.weight A.γ) :
    (⟪A.restrictedP hl x.u p,p⟫_ℂ).re - (⟪A.restrictedP hl (x.v+1) p,p⟫_ℂ).re =
      ((x.u:ℝ)-(x.v+1)) * (⟪A.restrictedHK hl x.γ p,p⟫_ℂ).re := by
  change A.quadraticForm L x.u p.val - A.quadraticForm L (x.v+1) p.val =
    _ * (⟪A.H L.defining (L.K x.γ p.val),p.val⟫_ℂ).re
  rw [A.form_difference p.property,Space.slope_apply,Space.K_apply,Row.γ]
  push_cast
  rw [show (x.u:ℂ)+(x.v+1)-1 = x.u+x.v by ring]

/-- A common zero of the constant and linear terms cannot survive on the quotient. -/
theorem upper_leading (ha : A.Presents D) (hl : L.Rational) (he : Extreme x D)
    (hb : AtMost x.γ D) (hx : x.v < x.u) (hk : (A.restrictedHK hl x.γ).IsPositive)
    (hc : (A.restrictedP hl (x.v+1)).IsPositive) :
    (A.restricted hl.defining).IsPositive := by
  have hd : (x.v:ℝ)+1 ≤ x.u := by exact_mod_cast (show x.v+1 ≤ x.u by omega)
  have hp : (A.restrictedP hl x.u).IsPositive := by
    refine ⟨restrictedP_symm ha hl _,fun p ↦ ?_⟩
    exact le_trans (hc.2 p) (sub_nonneg.mp ((inner_shift x hl p).symm ▸
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ (⟪A.restrictedHK hl x.γ p,p⟫_ℂ).re from hk.2 p)))
  refine Hermitian.leading_positive (C := A.derivative hl x.u)
    (fun s ↦ A.restrictedP hl (x.u+s)) (restricted_symm ha hl.defining) hp
    (fun _ ↦ restrictedP_symm ha hl _) (fun s v ↦ (restricted_taylor A hl _ s v).symm)
    ?_ (fun _ ↦ restricted_kernel ha hl _) (upper_regular ha hl he)
  intro p hz hn
  have hpos : 0 < (⟪A.restrictedHK hl x.γ p,p⟫_ℂ).re := by
    refine lt_of_le_of_ne (hk.2 p) fun h ↦ hn (Subtype.ext ?_)
    apply common_kernel ha hl hb x.u 0 p.property (congrArg Subtype.val (Hermitian.null hk h.symm))
    rw [Complex.ofReal_zero,zero_smul,add_zero]
    exact congrArg Subtype.val hz
  have h₀ : (x.v:ℝ)+1 = x.u := by
    by_contra hne
    have h := inner_shift x hl p
    rw [hz,inner_zero_left,Complex.zero_re,zero_sub] at h
    exact (mul_pos (sub_pos.mpr (lt_of_le_of_ne hd hne)) hpos).not_ge
      (h ▸ neg_nonpos.mpr (show 0 ≤ (⟪A.restrictedP hl (x.v+1) p,p⟫_ℂ).re from hc.2 p))
  have hder : A.derivative hl x.u p = A.restrictedHK hl x.γ p := by
    apply Subtype.ext
    rw [derivative_apply]
    change A.H L.defining (L.slope (2*x.u) p.val) = A.H L.defining (L.K x.γ p.val)
    rw [Space.slope_apply,Space.K_apply,Row.γ,Int.cast_add]
    have h₁ : (x.v:ℂ)+1 = x.u := by exact_mod_cast congrArg Complex.ofReal h₀
    rw [show ((2*(x.u:ℝ) : ℝ) : ℂ)-1 = x.u+(x.v:ℂ) by push_cast; linear_combination -h₁]
  rwa [hder]

end Upq.Angular.Order
