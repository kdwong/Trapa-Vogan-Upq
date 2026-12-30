import Upq.CrossCup

/-! # The two contractions of the partial transpose -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A) (hl : L.Rational) {w : L.paired.V} (hw : w ∈ L.paired.weight A.γ)

theorem trace_weight (hw' : w ∈ L.paired.weight γ) :
    L.tracePair w ∈ L.paired.weight γ :=
  map_weight _ L.cup_eqv (map_weight _ L.cap_eqv hw')

include hl hw

theorem trace_QQ (z : ℝ) :
    L.tracePair (A.QQ L z w) =
    L.tracePair (A.P L.contragredient (1-n-z) w) := by
  rw [← A.bend_inside L hl hw]
  change L.cup (L.cap (L.freeOut (L.cross
    (A.P L.tripleDual (1-n-z) (L.cross (L.freeIn w)))))) = _
  rw [cap_cross,capFirst_P,cap_cross_in]
  rfl

theorem QQ_trace (z : ℝ) :
    A.QQ L z (L.tracePair w) =
    A.P L.contragredient (1-n-z) (L.tracePair w) := by
  rw [← A.bend_inside L hl (trace_weight hw)]
  change L.freeOut (L.cross (A.P L.tripleDual (1-n-z) (L.cross (L.freeIn (L.cup (L.cap w)))))) = _
  rw [cup_cross,cupLast_P,cup_cross_out]
  rfl

end Order
end Upq.Angular
