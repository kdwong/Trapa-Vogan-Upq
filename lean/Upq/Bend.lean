import Upq.DualContraction

/-! # Tensor adjunction for the partial transpose in (80) -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

abbrev tripleDual := L.contragredient.contragredient.defining

def entry3 (i k j : Fin n) : L.tripleDual.V →ₗ[ℂ] L.V :=
  L.component j ∘ₗ L.contragredient.component k ∘ₗ L.contragredient.contragredient.component i

theorem entry3_apply (i k j : Fin n) (y : L.tripleDual.V) :
    L.entry3 i k j y = L.component j (L.contragredient.component k
      (L.contragredient.contragredient.component i y)) := rfl

theorem entry3_E (i k j p q : Fin n) (y : L.tripleDual.V) :
    L.entry3 i k j (L.tripleDual.E p q y) =
    L.E p q (L.entry3 i k j y) - (if q = j then L.entry3 i k p y else 0) -
      (if q = k then L.entry3 i p j y else 0) + (if p = i then L.entry3 q k j y else 0) := by
  rw [entry3_apply,defining_apply,map_add,map_add,contragredient_apply,map_sub,
    contragredient_apply]
  split_ifs <;> simp only [map_zero] <;> rfl

def bendOut : L.tripleDual.V →ₗ[ℂ] L.Bundle :=
  L.assemble fun k ↦ ∑ i, L.entry3 i k i

theorem bendOut_apply (y : L.tripleDual.V) (k) :
    L.component k (L.bendOut y) = ∑ i, L.entry3 i k i y := by
  rw [bendOut,assemble_apply,LinearMap.sum_apply]

theorem bendOut_eqv (p q : Fin n) (y : L.tripleDual.V) :
    L.contragredient.E p q (L.bendOut y) = L.bendOut (L.tripleDual.E p q y) := by
  apply L.bundle_ext
  intro k
  rw [contragredient_apply,bendOut_apply,bendOut_apply,bendOut_apply,map_sum]
  rw [sum_congr (s₂ := univ) rfl (fun i _ ↦ L.entry3_E i k i p q y)]
  simp only [sum_add_distrib,sum_sub_distrib]
  by_cases h : q = k <;> simp [h]
  abel

theorem entry3_cup (x : L.Bundle) (i k j : Fin n) :
    L.entry3 i k j (L.contragredient.cup x) =
    if i = k then L.component j x else 0 := by
  rw [entry3_apply,cup_apply,insert_apply]
  split <;> simp

end Space
end Upq.Angular
