import Upq.TradeExchange

/-! # The transposition on two defining factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {p q : L.defining.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space

def turn (L : Space n) : Module.End ℂ L.defining.Bundle := L.trade

theorem turn_apply (L : Space n) (p : L.defining.Bundle) (i j : Fin n) :
    L.component j (L.defining.component i (L.turn p)) =
    L.component i (L.defining.component j p) := rfl

theorem turn_twice (L : Space n) (p : L.defining.Bundle) : L.turn (L.turn p) = p :=
  L.trade_twice p

theorem turn_equiv (L : Space n) (i j : Fin n) (p : L.defining.Bundle) :
    L.defining.defining.E i j (L.turn p) = L.turn (L.defining.defining.E i j p) := by
  have h := L.shuffle_equiv (swap (0:Fin 2) 1) i j p
  rw [L.trade_swap,L.trade_swap] at h
  exact h

theorem turn_weight (hp : p ∈ L.defining.defining.weight γ) :
    L.turn p ∈ L.defining.defining.weight γ := map_weight _ L.turn_equiv hp

theorem turn_adjoint (L : Space n) (p q : L.defining.Bundle) :
    ⟪L.turn p,q⟫_ℂ = ⟪p,L.turn q⟫_ℂ := by
  have h : ⟪L.turn p,L.turn (L.turn q)⟫_ℂ = ⟪p,L.turn q⟫_ℂ := L.trade_inner p _
  rwa [turn_twice] at h

def crossingAt (L : Space n) (z t : ℝ) : Module.End ℂ L.defining.Bundle :=
  ((z:ℂ)-t) • 1 + L.turn

theorem crossing_apply (L : Space n) (z t : ℝ) (p : L.defining.Bundle) :
    L.crossingAt z t p = ((z:ℂ)-t) • p + L.turn p := rfl

theorem crossing_equiv (L : Space n) (z t : ℝ) (i j : Fin n) (p : L.defining.Bundle) :
    L.defining.defining.E i j (L.crossingAt z t p) =
    L.crossingAt z t (L.defining.defining.E i j p) := by
  rw [crossing_apply,map_add,map_smul,turn_equiv,crossing_apply]

theorem crossing_adjoint (L : Space n) (z t : ℝ) (p q : L.defining.Bundle) :
    ⟪L.crossingAt z t p,q⟫_ℂ = ⟪p,L.crossingAt z t q⟫_ℂ := by
  rw [crossing_apply,crossing_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,map_sub,Complex.conj_ofReal,Complex.conj_ofReal,turn_adjoint]

end Space
end Upq.Angular
