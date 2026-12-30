import Upq.SpreadExchange

/-! # Linear interchange and commutation of opposite triangles -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

theorem lower_exchange (ha : A.Presents D) : A.LinearExchange A.upperEnd := by
  intro d L i j x hl hne hx z w
  apply Difference.quadratic (B := A.position L i z) (C := A.position L j w)
    (q := 2) (by norm_num)
  intro k
  have h := spread_exchange ha hl hne hx k (z+k) (w+k)
  rw [plus_operator,plus_operator,Complex.ofReal_add,Complex.ofReal_add,
    add_sub_add_right_eq_sub] at h
  exact h

theorem upper_exchange (ha : A.Presents D) : A.reverse.LinearExchange A.lowerEnd := by
  intro d L i j x hl hne hx z w
  apply Difference.quadratic (B := A.position L i z) (C := A.position L j w)
    (q := -2) (by norm_num)
  intro k
  have h := spread_exchange ha hl hne hx k (z-k) (w-k)
  rw [minus_operator,minus_operator,Complex.ofReal_sub,Complex.ofReal_sub,
    sub_sub_sub_cancel_right] at h
  rw [neg_mul,neg_smul,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg]
  exact h

theorem opposite_commute (ha : A.Presents D) (hl : L.Rational) (hne : i ≠ j)
    (hx : x ∈ (L.power (d+1)).weight A.γ) (z w : ℝ) :
    A.line L A.upperEnd i z (A.reverse.line L A.lowerEnd j w x) =
    A.reverse.line L A.lowerEnd j w (A.line L A.upperEnd i z x) := by
  apply Difference.cubic (B := A.position L i z) (C := A.position L j w)
    (s := (z:ℂ)-w) (S := L.shuffle (swap i j))
  intro k
  have h := spread_exchange ha hl hne hx k (z+k) (w-k)
  rw [plus_operator,minus_operator,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_natCast,show (z:ℂ)+k-(w-k) = (z:ℂ)-w+2*k by ring] at h
  exact h

end Order
end Upq.Angular
