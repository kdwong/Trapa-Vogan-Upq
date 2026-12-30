import Upq.PositionOn

/-! # Self-adjointness and the initial sign on the restricted multiplicity spaces -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}
namespace Order
open Hermitian
variable (hl : L.Rational) {i j k : Fin (d+1)}

variable (ha : A.Presents D)
include ha

theorem signed_symmetric (ε : ℝ) (i j : Fin d) :
    (A.restricted (hl.power d) * L.signedSwap A.γ ε i j).IsSymmetric := by
  intro x y
  change ⟪A.H _ ((ε:ℂ) • L.shuffle (swap i j) x.val),y.val⟫_ℂ =
    ⟪x.val,A.H _ ((ε:ℂ) • L.shuffle (swap i j) y.val)⟫_ℂ
  rw [map_smul,map_smul,inner_smul_left,Complex.conj_ofReal,inner_smul_right,shuffle_H hl,
    Space.shuffle_adjoint,swap_inv,hermitian ha (hl.power d) x.property (L.shuffle_weight _ y.property)]

theorem family_symmetric (a : ℤ) (ε : ℝ) (i : Fin (d+1)) (t : ℝ) :
    (A.restricted (hl.power (d+1)) * A.family hl a ε i t).IsSymmetric :=
  fun x y ↦ position_hermitian hl i _ ha x.property y.property

theorem family_positive (hp : Opposition.polynomial D a) (ε : ℝ) (i : Fin (d+1)) :
    (A.restricted (hl.power (d+1)) * A.family hl a ε i 0).IsPositive := by
  refine ⟨family_symmetric hl ha a ε i 0,fun x ↦ ?_⟩
  change 0 ≤ (⟪A.H (L.power (d+1)) (A.position L i (a+ε*0) x.val),x.val⟫_ℂ).re
  rw [mul_zero,add_zero]
  exact position_nonnegative hl i ha hp x.property

end Order
end Upq.Angular
