import Upq.HeadTriangles

/-! # Inversion in the two summands of the initial weight space -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
variable {x : Row} (F : L.HeadFace M x.γ) (hm : M.Rational)
include hm

theorem first_inverse {z : ℝ} {u y : L.Bundle}
    (hu : z ≠ (x.u:ℝ)) (hv : z ≠ (x.v:ℝ)) (hy : A.P L z y = L.K x.γ u) :
    ∃ w : M.Bundle, (A.prepend x 0).P M z w = F.lift u ∧ ∀ r : L.Bundle,
      ⟪F.lift r,w⟫_ℂ =
        (((z-x.u)⁻¹ * (z-x.v)⁻¹ : ℝ) : ℂ) * ⟪L.K x.γ r,u⟫_ℂ +
        ((((z-x.u)⁻¹-1) * ((z-x.v)⁻¹-1) : ℝ) : ℂ) * ⟪L.K x.γ r,y⟫_ℂ := by
  let a := ((z:ℂ)-x.u)⁻¹
  let c := ((z:ℂ)-x.v)⁻¹
  let q := (a-1) • y
  let p := c • (a • u + q)
  have h₁ : (z:ℂ)-x.u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu)
  have h₂ : (z:ℂ)-x.v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv)
  have hh : ((z:ℂ)-x.v) • p - q = a • u := by
    rw [show p = ((z:ℂ)-x.v)⁻¹ • (a • u + q) from rfl,smul_inv_smul₀ h₂,add_sub_cancel_right]
  refine ⟨F.pair p q,?_,?_⟩
  · rw [A.prepend_P,A.head_action x F hm,hh,F.lift_apply,
      show a = ((z:ℂ)-x.u)⁻¹ from rfl,smul_inv_smul₀ h₁]
    congr 1
    rw [show q = (a-1) • y from rfl,map_smul,hy,map_smul]
    dsimp only [a]
    module
  · intro r
    rw [F.lift_apply,F.pair_inner hm,inner_neg_left]
    simp only [p,q,inner_smul_right,inner_add_right,a,c]
    push_cast
    ring

end Order
end Upq.Angular
