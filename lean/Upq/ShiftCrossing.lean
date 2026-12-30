import Upq.DiagonalDrop
import Upq.AdjugateExchange

/-! # The identity between the two polynomials in the common signed order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order

theorem Starts.crossing (h : A.Starts j) (u v : Weight n) (z : ℝ) (x : L.Bundle) :
    L.turn (A.oriented L.defining u v z (L.turn (L.crossingAt z (v j) (L.defining.insertAt j x)))) =
      ((z:ℂ) - v j) • L.defining.insertAt j (A.oriented L u (v-box j) z x) := by
  have he : L.turn (L.crossingAt z (v j) (L.defining.insertAt j x)) =
      ((z:ℂ) - v j) • L.innerInsert j x + L.defining.insertAt j x := by
    rw [crossing_apply,map_add,map_smul,turn_twice,Complex.ofReal_intCast]
    rfl
  rw [he,oriented,Module.End.mul_apply,map_add,map_smul,h.insert_up,← smul_add,h.inner_up,
    map_smul,h.inner_down,map_smul,innerInsert,comp_apply,turn_twice]
  rfl

theorem same_oriented (A B : Order n) (σ : Perm (Fin n)) (L : Space n) (u v : Weight n) (z : ℝ) :
    (A.reorder σ).oriented L u v z = (B.reorder σ).oriented L u v z := by
  apply LinearMap.ext
  intro x
  have hup : (A.reorder σ).up L v z x = (B.reorder σ).up L v z x := by
    apply L.bundle_ext
    intro i
    rw [up_apply,up_apply]
    rfl
  rw [oriented,oriented,Module.End.mul_apply,Module.End.mul_apply,hup]
  apply L.bundle_ext
  intro i
  rw [down_apply,down_apply]
  rfl

theorem SignedMap.after_lift {σ : Perm (Fin n)} (X : A.SignedMap σ u v)
    (ha : A.Presents D) (hl : L.Rational) {p : L.defining.Bundle}
    (hp : p ∈ L.defining.defining.weight A.γ) (z t : ℝ) :
    X.f L.defining.defining (A.adjugate L.defining t (A.liftStep L t z p)) =
    L.turn ((A.reorder σ).oriented L.defining u v z (L.turn (L.crossingAt z t
      (X.f L.defining.defining (A.adjugate L.defining t p))))) := by
  have hh := hl.defining.defining
  have hw := map_weight _ (L.crossing_equiv z t) (adjugate_weight hl.defining hp t)
  rw [liftStep,comp_apply,adjugate_exchange ha hl hp,X.inside hl z hw,
    X.natural hh hh _ (L.crossing_equiv z t)]

end Order
end Upq.Angular
