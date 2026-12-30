import Upq.PositionExchange
import Upq.WeightForm
import Upq.CompactSigns

/-! # The opposition form in a specified tensor position -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}

namespace Order
variable (hl : L.Rational) (i : Fin (d+1)) (z : ℝ) {x y : (L.power (d+1)).V}

include hl
theorem position_weight (A : Order n) (hx : x ∈ (L.power (d+1)).weight A.γ) :
    A.position L i z x ∈ (L.power (d+1)).weight A.γ :=
  L.shuffle_weight _ (A.P_weight (hl.power d) _ (L.shuffle_weight _ hx))

theorem shuffle_H (σ : Perm (Fin d)) (A : Order n) (v : (L.power d).V) :
    A.H (L.power d) (L.shuffle σ v) = L.shuffle σ (A.H (L.power d) v) :=
  (L.permuteFactors σ).opposition (hl.power _) (hl.power _) A v

theorem position_pair (A : Order n) (x y : (L.power (d+1)).V) :
    ⟪A.H (L.power (d+1)) (A.position L i z x),y⟫_ℂ =
    ⟪A.H (L.power (d+1)) (A.P (L.power d) z (L.shuffle (swap 0 i) x)),
      L.shuffle (swap 0 i) y⟫_ℂ := by
  rw [position_apply,shuffle_H hl,Space.shuffle_adjoint,swap_inv]

theorem position_hermitian (ha : A.Presents D) (hx : x ∈ (L.power (d+1)).weight A.γ)
    (hy : y ∈ (L.power (d+1)).weight A.γ) :
    ⟪A.H (L.power (d+1)) (A.position L i z x),y⟫_ℂ =
    ⟪x,A.H (L.power (d+1)) (A.position L i z y)⟫_ℂ := by
  rw [position_pair hl,position_apply,shuffle_H hl]
  have he := polynomial_hermitian ha (hl.power d) (L.shuffle_weight (swap 0 i) hx)
    (L.shuffle_weight (swap 0 i) hy) z
  rw [Space.shuffle_adjoint,swap_inv] at he
  exact he

theorem position_nonnegative (ha : A.Presents D) (hp : Opposition.polynomial D a)
    (hx : x ∈ (L.power (d+1)).weight A.γ) :
    0 ≤ (⟪A.H (L.power (d+1)) (A.position L i a x),x⟫_ℂ).re := by
  rw [position_pair hl]
  exact hp A ha _ (hl.power d) _ (L.shuffle_weight _ hx)

end Order
end Upq.Angular
