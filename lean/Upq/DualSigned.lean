import Upq.BendIdentity

/-! # Equation (80), generation and signed comparison for the dual polynomial -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}

theorem Space.map_weight (f : L.V →ₗ[ℂ] M.V)
    (he : ∀ i j x, M.E i j (f x) = f (L.E i j x))
    {w : L.V} (hw : w ∈ L.weight γ) : f w ∈ M.weight γ := by
  intro i
  rw [he,hw,map_smul]

namespace Order

theorem Q_as_bend (A : Order n) (hl : L.Rational) (hx : x ∈ L.contragredient.weight A.γ)
    (z : ℝ) : A.Q L z x =
    L.bendOut (A.P L.contragredient.contragredient (1-n-z) (L.contragredient.cup x)) := by
  rw [Q,← oriented_P]
  exact A.co_as_bend L A.upperEnd A.lowerEnd z x hl hx

theorem Q_weight (A : Order n) (hl : L.Rational) (hx : x ∈ L.contragredient.weight A.γ)
    (z : ℝ) : A.Q L z x ∈ L.contragredient.weight A.γ := by
  rw [A.Q_as_bend hl hx]
  exact map_weight _ L.bendOut_eqv (A.P_weight hl.contragredient.contragredient _
    (map_weight _ L.contragredient.cup_eqv hx))

theorem Generated.dual (hl : L.Rational) (h : A.Generated L.contragredient x) (z : ℝ) :
    A.Generated L.contragredient (A.Q L z x) := by
  rw [A.Q_as_bend hl h.weight]
  have ht := hl.contragredient.contragredient.defining
  exact .natural ht hl.contragredient L.bendOut L.bendOut_eqv
    (.auxiliary hl.contragredient.contragredient _
      (.natural hl.contragredient ht _ L.contragredient.cup_eqv h))

theorem SignedMap.dual {σ : Perm (Fin n)} (X : A.SignedMap σ u v)
    (he : A.Endpoints u v) (hl : L.Rational) (hx : x ∈ L.contragredient.weight A.γ) (z : ℝ) :
    X.f L.contragredient (A.Q L z x) =
      (A.reorder σ).coOriented L u v z (X.f L.contragredient x) := by
  have ht := hl.contragredient.contragredient.defining
  rw [A.Q_as_bend hl hx,X.natural ht hl.contragredient _ L.bendOut_eqv,
    X.polynomial hl.contragredient.contragredient _ (map_weight _ L.contragredient.cup_eqv hx),
    X.natural hl.contragredient ht _ L.contragredient.cup_eqv,
    co_as_bend _ _ _ _ _ _ hl (by rw [he.sum]; exact X.weight hl.contragredient _ hx)]

end Order
end Upq.Angular
