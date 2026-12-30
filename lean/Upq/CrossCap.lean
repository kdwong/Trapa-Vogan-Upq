import Upq.PairedDual

/-! # Contraction after the interchange of defining factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

def capFirst : L.four.V →ₗ[ℂ] L.paired.V :=
  L.tripleDual.tensorMap L.contragredient L.contragredient.cap

theorem capFirst_P (A : Order n) (z : ℝ) (y : L.four.V) :
    L.capFirst (A.P L.tripleDual z y) = A.P L.contragredient z (L.capFirst y) :=
  (tensor_polynomial _ L.contragredient.cap_eqv _ _ _).symm

theorem cap_cross (y : L.four.V) :
    L.cap (L.freeOut (L.cross y)) = L.cap (L.capFirst y) := by
  rw [cap_apply,cap_apply]
  have hh (i : Fin n) : L.component i (L.contragredient.component i (L.freeOut (L.cross y))) =
      ∑ j, L.entry3 j i j (L.tripleDual.component i (L.cross y)) := L.bendOut_apply _ i
  rw [sum_congr rfl (fun i _ ↦ hh i),sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [capFirst,tensor_component,cap_apply,map_sum]
  rfl

theorem cap_cross_in (x : L.paired.V) : L.capFirst (L.cross (L.freeIn x)) = x := by
  apply L.contragredient.bundle_ext
  intro i
  apply L.bundle_ext
  intro j
  rw [capFirst,tensor_component,cap_apply,map_sum]
  trans ∑ k, if i = k then L.component j (L.contragredient.component k x) else 0
  · exact sum_congr rfl fun k _ ↦ L.entry3_cup (L.contragredient.component k x) i k j
  simp

end Space
end Upq.Angular
