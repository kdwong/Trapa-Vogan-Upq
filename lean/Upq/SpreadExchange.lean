import Upq.LinearPosition
import Upq.ThirdDifference
import Upq.PositionExchange

/-! # Interchange for the displaced list -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

theorem plus_operator (A : Order n) (L : Space n) (r : ℕ) (i : Fin (d+1)) (z : ℝ) :
    (A.spread r).position L i (z+r) =
      A.position L i z + ((2:ℂ)*r) • A.line L A.upperEnd i z :=
  by
    apply LinearMap.ext
    intro y
    rw [LinearMap.add_apply,LinearMap.smul_apply,A.spread_plus]

theorem minus_operator (A : Order n) (L : Space n) (r : ℕ) (i : Fin (d+1)) (z : ℝ) :
    (A.spread r).position L i (z-r) =
      A.position L i z - ((2:ℂ)*r) • A.reverse.line L A.lowerEnd i z :=
  by
    apply LinearMap.ext
    intro y
    rw [LinearMap.sub_apply,LinearMap.smul_apply,A.spread_minus]

theorem spread_exchange (ha : A.Presents D) (hl : L.Rational) (hne : i ≠ j)
    (hx : x ∈ (L.power (d+1)).weight A.γ) (r : ℕ) (z w : ℝ) :
    Angular.difference (L.shuffle (swap i j)) ((z:ℂ)-w)
      ((A.spread r).position L i z) ((A.spread r).position L j w) x = 0 :=
  by
    unfold Angular.difference
    exact sub_eq_zero.mpr (position_exchange (A.spread_presents ha r) hl hne z w
      (by rw [spread_γ]; exact hx))

def LinearExchange (A : Order n) (u : Weight n) : Prop :=
  ∀ {d : ℕ} {L : Space n} {i j : Fin (d+1)} {x : (L.power (d+1)).V},
    L.Rational → i ≠ j → x ∈ (L.power (d+1)).weight A.γ → ∀ z w : ℝ,
    Angular.difference (L.shuffle (swap i j)) ((z:ℂ)-w) (A.line L u i z) (A.line L u j w) x = 0

end Order
end Upq.Angular
