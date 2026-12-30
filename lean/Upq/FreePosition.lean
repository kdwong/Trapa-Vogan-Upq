import Upq.TradeExchange

/-! # Insertion and contraction with an additional free defining factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

abbrev paired := L.contragredient.defining
abbrev four := L.tripleDual.defining

def freeIn : L.paired.V →ₗ[ℂ] L.four.V :=
  L.contragredient.tensorMap L.tripleDual L.contragredient.cup

def freeOut : L.four.V →ₗ[ℂ] L.paired.V :=
  L.tripleDual.tensorMap L.contragredient L.bendOut

def cross : Module.End ℂ L.four.V := L.contragredient.contragredient.trade

theorem freeIn_weight (A : Order n) {x : L.paired.V} (hx : x ∈ L.paired.weight A.γ) :
    L.freeIn x ∈ L.four.weight A.γ :=
  map_weight _ (tensor_equiv _ L.contragredient.cup_eqv) hx

theorem free_P_in (A : Order n) (z : ℝ) (x : L.paired.V) :
    A.P L.tripleDual z (L.freeIn x) = L.freeIn (A.P L.contragredient z x) :=
  tensor_polynomial _ L.contragredient.cup_eqv _ _ _

theorem free_P_out (A : Order n) (z : ℝ) (y : L.four.V) :
    L.freeOut (A.P L.tripleDual z y) = A.P L.contragredient z (L.freeOut y) :=
  (tensor_polynomial _ L.bendOut_eqv _ _ _).symm

theorem cross_twice (y : L.four.V) : L.cross (L.cross y) = y :=
  L.contragredient.contragredient.trade_twice y

theorem cross_trace (x : L.paired.V) : L.freeOut (L.cross (L.freeIn x)) = L.tracePair x := by
  apply L.contragredient.bundle_ext
  intro i
  apply L.bundle_ext
  intro k
  rw [freeOut,tensor_component,bendOut_apply,tracePair,comp_apply,cup_apply,
    insert_apply,cap_apply]
  trans ∑ j, (if i = k then L.component j (L.contragredient.component j x) else 0)
  · exact sum_congr rfl fun j _ ↦ L.entry3_cup (L.contragredient.component j x) i k j
  split <;> simp_all

end Space
end Upq.Angular
