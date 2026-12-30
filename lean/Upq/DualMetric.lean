import Upq.ReflectedPolynomial

/-! # The dual sign hypothesis and self-adjointness -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (ha : A.Presents D) (hl : L.Rational)
include ha hl

theorem Q_hermitian {y : L.Bundle} (hx : x ∈ L.contragredient.weight A.γ)
    (hy : y ∈ L.contragredient.weight A.γ) (z : ℝ) :
    ⟪A.H L.contragredient (A.Q L z x),y⟫_ℂ =
    ⟪x,A.H L.contragredient (A.Q L z y)⟫_ℂ := by
  have hh := polynomial_hermitian ha.reflect hl.reflect
    (L.reverseAux_weight A hx) (L.reverseAux_weight A hy) z
  rwa [reflected_P,reflected_P,L.reverseAux_H hl A (A.Q_weight hl hx z),
    L.reverseAux_H hl A (A.Q_weight hl hy z),L.reverseAux_inner,L.reverseAux_inner] at hh

theorem Q_sign {a : ℤ} (hp : Opposition.polynomial (dual D) a)
    (hx : x ∈ L.contragredient.weight A.γ) :
    0 ≤ (⟪A.H L.contragredient (A.Q L a x),x⟫_ℂ).re := by
  have hh := hp _ ha.reflect _ hl.reflect _ (L.reverseAux_weight A hx)
  rwa [reflected_P,L.reverseAux_H hl A (A.Q_weight hl hx _),L.reverseAux_inner] at hh

theorem Q_radical (hx : x ∈ L.contragredient.weight A.γ)
    (he : A.H L.contragredient x = 0) (z : ℝ) :
    A.H L.contragredient (A.Q L z x) = 0 := by
  have ht := hl.contragredient.contragredient.defining
  rw [Q_as_bend A hl hx,opposition_map ht hl.contragredient _ L.bendOut_eqv,
    polynomial_radical ha hl.contragredient.contragredient (map_weight _ L.contragredient.cup_eqv hx)
      (by rw [opposition_map hl.contragredient ht _ L.contragredient.cup_eqv,he,map_zero]),
    map_zero]

end Order
end Upq.Angular
