import Upq.RotateFree

/-! # Compatibility of partial transposition with the free position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

theorem freeMap_in (x : L.paired.V) :
    L.freeMap (L.cross (L.freeIn x)) = L.defining.contragredient.cup (L.trade x) := by
  apply L.defining.contragredient.contragredient.bundle_ext
  intro i
  apply L.defining.contragredient.bundle_ext
  intro k
  apply L.defining.bundle_ext
  intro j
  apply L.bundle_ext
  intro s
  change L.entry3 i k j (L.contragredient.cup (L.contragredient.component s x)) =
    L.component s (L.defining.entry3 i k j (L.defining.contragredient.cup (L.trade x)))
  rw [entry3_cup,entry3_cup,apply_ite (L.component s),map_zero,trade_apply]

theorem freeMap_out (y : L.four.V) :
    L.freeOut (L.cross y) = L.trade (L.defining.bendOut (L.freeMap y)) := by
  apply L.contragredient.bundle_ext
  intro s
  apply L.bundle_ext
  intro k
  change L.component k (L.bendOut (L.tripleDual.component s (L.cross y))) =
    L.component s (L.defining.component k (L.defining.bendOut (L.freeMap y)))
  rw [bendOut_apply,bendOut_apply,map_sum]
  rfl

end Space
end Upq.Angular
