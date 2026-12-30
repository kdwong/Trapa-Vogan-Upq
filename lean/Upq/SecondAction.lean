import Upq.TwoDefining
import Upq.SignedMap

/-! # The action on the second defining factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {p q : L.defining.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order

theorem inside_apply (A : Order n) (L : Space n) (z : ℝ) (p : L.defining.Bundle) :
    A.inside L z p = L.turn (A.P L.defining z (L.turn p)) := rfl

theorem inside_weight (A : Order n) (hl : L.Rational) (z : ℝ)
    (hp : p ∈ L.defining.defining.weight A.γ) :
    A.inside L z p ∈ L.defining.defining.weight A.γ :=
  turn_weight (A.P_weight hl.defining z (turn_weight hp))

theorem inside_adjoint (ha : A.Presents D) (hl : L.Rational) (z : ℝ)
    (hp : p ∈ L.defining.defining.weight A.γ) (hq : q ∈ L.defining.defining.weight A.γ) :
    ⟪A.H L.defining.defining (A.inside L z p),q⟫_ℂ =
    ⟪A.H L.defining.defining p,A.inside L z q⟫_ℂ := by
  have hh := hl.defining.defining
  rw [inside_apply,inside_apply,opposition_map hh hh _ L.turn_equiv,turn_adjoint,
    polynomial_adjoint ha hl.defining (turn_weight hp) (turn_weight hq),
    opposition_map hh hh _ L.turn_equiv,turn_adjoint]

theorem SignedMap.inside {σ : Perm (Fin n)} (X : A.SignedMap σ u v)
    (hl : L.Rational) (z : ℝ) (hp : p ∈ L.defining.defining.weight A.γ) :
    X.f L.defining.defining (A.inside L z p) =
    L.turn ((A.reorder σ).oriented L.defining u v z (L.turn (X.f L.defining.defining p))) := by
  have hh := hl.defining.defining
  rw [inside_apply,X.natural hh hh _ L.turn_equiv,X.polynomial hl.defining _ (turn_weight hp),
    X.natural hh hh _ L.turn_equiv]

theorem exchange_crossing (ha : A.Presents D) (hl : L.Rational) (t z : ℝ)
    (hp : p ∈ L.defining.defining.weight A.γ) :
    A.P L.defining t (A.inside L z (L.crossingAt z t p)) =
      L.crossingAt z t (A.inside L z (A.P L.defining t p)) := by
  have he := trade_exchange ha hl t z hp
  rw [← neg_sub (z:ℂ),neg_smul,neg_smul,sub_eq_add_neg (-_),sub_eq_add_neg (-_),← neg_add,
    ← neg_add,neg_inj] at he
  rw [crossing_apply,crossing_apply,map_add,map_smul,map_add,map_smul]
  exact he

end Order
end Upq.Angular
