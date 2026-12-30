import Upq.RotateEnds

/-! # Dual polynomial in the presence of a free defining factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L)
def QQ (z : ℝ) : Module.End ℂ L.paired.V :=
  L.trade ∘ₗ A.Q L.defining z ∘ₗ L.trade

theorem QQ_apply (z : ℝ) (x : L.paired.V) :
    A.QQ L z x = L.trade (A.Q L.defining z (L.trade x)) := rfl


theorem bend_inside (hl : L.Rational) {x : L.paired.V} (hx : x ∈ L.paired.weight A.γ)
    (z : ℝ) :
    L.freeOut (A.inside L.contragredient.contragredient (1-n-z) (L.freeIn x)) =
    A.QQ L z x := by
  change L.freeOut (L.cross (A.P L.tripleDual (1-n-z) (L.cross (L.freeIn x)))) = _
  rw [L.freeMap_out,L.freeMap_P,L.freeMap_in,QQ_apply,
    A.Q_as_bend hl.defining (map_weight _ L.trade_equiv hx)]

theorem bend_right (t : ℝ) (x : L.paired.V) :
    L.freeOut (A.inside L.contragredient.contragredient t (L.cross (L.freeIn x))) =
    L.tracePair (A.P L.contragredient t x) := by
  change L.freeOut (L.cross (A.P L.tripleDual t (L.cross (L.cross (L.freeIn x))))) = _
  rw [cross_twice,free_P_in,cross_trace]

theorem bend_left (t : ℝ) (x : L.paired.V) :
    L.freeOut (L.cross (A.inside L.contragredient.contragredient t (L.freeIn x))) =
    A.P L.contragredient t (L.tracePair x) := by
  change L.freeOut (L.cross (L.cross (A.P L.tripleDual t (L.cross (L.freeIn x))))) = _
  rw [cross_twice,free_P_out,cross_trace]

end Order
end Upq.Angular
