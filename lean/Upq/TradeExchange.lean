import Upq.Trade
import Upq.PositionExchange

/-! # The two-position interchange relation in tensor coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

theorem trade_swap (x : (L.power 2).V) :
    L.shuffle (swap (0:Fin 2) 1) x = L.trade x := by
  apply L.entries_ext
  intro a
  rw [entry_shuffle,entry_next,entry_next]
  change L.component ((a ∘ swap (0:Fin 2) 1) 1)
    (L.defining.component ((a ∘ swap (0:Fin 2) 1) 0) x) =
      L.component (a 0) (L.defining.component (a 1) x)
  rw [Function.comp_apply,Function.comp_apply,swap_apply_left,swap_apply_right]

end Space
namespace Order

def inside (A : Order n) (L : Space n) (t : ℝ) : Module.End ℂ L.defining.Bundle :=
  L.trade ∘ₗ A.P L.defining t ∘ₗ L.trade

theorem inside_pos (A : Order n) (L : Space n) (t : ℝ) (x : (L.power 2).V) :
    A.position L (1 : Fin 2) t x = A.inside L t x := by
  rw [position_apply,trade_swap,trade_swap]
  rfl

private theorem exchange_sign {V : Type} [AddCommGroup V] [Module ℂ V]
    (z t : ℂ) {a b c d : V} (he : (t-z) • b + d = (t-z) • a + c) :
    (z-t) • a - c = (z-t) • b - d := by
  rw [← neg_sub t z,neg_smul,neg_smul,sub_eq_add_neg _ c,sub_eq_add_neg _ d,← neg_add,← neg_add,he]

private def PositionRel (W : Space n) (γ : Weight n) (z t : ℝ)
    (X Y S : Module.End ℂ W.V) : Prop :=
  ∀ y ∈ W.weight γ,
    ((t:ℂ)-z) • Y (X y) + S (Y (X y)) = ((t:ℂ)-z) • X (Y y) + X (Y (S y))

private theorem position_rel {d : ℕ} (ha : A.Presents D) (hl : L.Rational)
    (i j : Fin (d+1)) (hne : j ≠ i) (z t : ℝ) :
    PositionRel (L.power (d+1)) A.γ z t (A.position L i z) (A.position L j t)
      (L.shuffle (swap i j)) := by
  rw [swap_comm i j]
  exact fun _ hy ↦ position_exchange ha hl hne t z hy

private theorem trade_rel (ha : A.Presents D) (hl : L.Rational) (z t : ℝ) :
    PositionRel L.defining.defining A.γ z t (A.P L.defining z)
      (A.inside L t) L.trade := by
  have h := position_rel (d := 1) ha hl 0 1 (by decide) z t
  have h₁ : A.position L (0 : Fin 2) z = A.P L.defining z :=
    LinearMap.ext (A.position_first (d := 1) L z)
  have h₂ : A.position L (1 : Fin 2) t = A.inside L t :=
    LinearMap.ext (A.inside_pos L t)
  have h₃ : L.shuffle (swap (0:Fin 2) 1) = L.trade := LinearMap.ext L.trade_swap
  rw [h₁,h₂,h₃] at h
  exact h

theorem trade_exchange (ha : A.Presents D) (hl : L.Rational)
    (z t : ℝ) {y : L.defining.Bundle} (hy : y ∈ L.defining.defining.weight A.γ) :
    ((z:ℂ)-t) • A.P L.defining z (A.inside L t y) -
      A.P L.defining z (A.inside L t (L.trade y)) =
    ((z:ℂ)-t) • A.inside L t (A.P L.defining z y) -
      L.trade (A.inside L t (A.P L.defining z y)) := by
  apply exchange_sign
  exact trade_rel ha hl z t y hy

end Order
end Upq.Angular
