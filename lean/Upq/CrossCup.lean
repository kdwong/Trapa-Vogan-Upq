import Upq.CrossCap

/-! # The corresponding identities for insertion of the identity tensor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

def insertPair : L.contragredient.V →ₗ[ℂ] L.tripleDual.V :=
  L.contragredient.trade ∘ₗ L.tensorMap L.paired L.cup

theorem insertPair_eqv (i j : Fin n) (x : L.Bundle) :
    L.tripleDual.E i j (L.insertPair x) = L.insertPair (L.contragredient.E i j x) := by
  rw [insertPair,comp_apply,comp_apply,L.contragredient.trade_back,
    cotensor_equiv (M := L.paired) L L.cup L.cup_eqv]

def cupLast : L.paired.V →ₗ[ℂ] L.four.V :=
  L.contragredient.tensorMap L.tripleDual L.insertPair

theorem cupLast_P (A : Order n) (z : ℝ) (x : L.paired.V) :
    A.P L.tripleDual z (L.cupLast x) = L.cupLast (A.P L.contragredient z x) :=
  tensor_polynomial _ L.insertPair_eqv _ _ _

theorem cup_cross (w : L.V) :
    L.cross (L.freeIn (L.cup w)) = L.cupLast (L.cup w) := by
  apply L.tripleDual.bundle_ext
  intro i
  apply L.contragredient.contragredient.bundle_ext
  intro s
  apply L.contragredient.bundle_ext
  intro k
  apply L.bundle_ext
  intro j
  change L.entry3 i k j (L.contragredient.cup (L.insertAt s w)) =
    L.component j (L.contragredient.component s (L.cup (L.component k (L.insertAt i w))))
  rw [entry3_cup,cup_apply,insert_apply,insert_apply,insert_apply]
  split_ifs <;> rfl

theorem cup_cross_out (x : L.paired.V) : L.freeOut (L.cross (L.cupLast x)) = x := by
  apply L.contragredient.bundle_ext
  intro s
  apply L.bundle_ext
  intro k
  rw [freeOut,tensor_component,bendOut_apply]
  trans ∑ j, if s = j then L.component k (L.contragredient.component j x) else 0
  · refine sum_congr rfl fun j _ ↦ ?_
    exact L.insert_apply s j _
  simp

end Space
end Upq.Angular
