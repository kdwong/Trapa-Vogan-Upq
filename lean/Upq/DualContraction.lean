import Upq.DualTriangles

/-! # The identity tensor and contraction on a defining and a dual factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

def cup : L.V →ₗ[ℂ] L.contragredient.Bundle := L.contragredient.assemble L.insertAt

def cap : L.contragredient.Bundle →ₗ[ℂ] L.V :=
  ∑ i, L.component i ∘ₗ L.contragredient.component i

def tracePair : Module.End ℂ L.contragredient.Bundle := L.cup ∘ₗ L.cap

theorem cup_apply (v : L.V) (i : Fin n) :
    L.contragredient.component i (L.cup v) = L.insertAt i v := rfl

theorem cap_apply (w : L.contragredient.Bundle) :
    L.cap w = ∑ i, L.component i (L.contragredient.component i w) := by
  simp only [cap,LinearMap.sum_apply,comp_apply]

theorem cap_cup (v : L.V) : L.cap (L.cup v) = (n:ℂ) • v := by
  rw [cap_apply]
  trans ∑ _i : Fin n, v
  · exact sum_congr rfl fun i _ ↦ by rw [cup_apply,insert_apply,if_pos rfl]
  rw [sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem cup_inner (v : L.V) (w : L.contragredient.Bundle) :
    ⟪L.cup v,w⟫_ℂ = ⟪v,L.cap w⟫_ℂ := by
  rw [L.contragredient.bundle_inner,cap_apply,inner_sum]
  apply sum_congr rfl
  intro i _
  rw [cup_apply,L.bundle_inner]
  rw [sum_eq_single i,insert_apply,if_pos rfl]
  · intro j _ hj
    rw [insert_apply,if_neg hj.symm,inner_zero_left]
  · simp

theorem cup_eqv (i j : Fin n) (v : L.V) :
    L.contragredient.defining.E i j (L.cup v) = L.cup (L.E i j v) := by
  apply L.contragredient.bundle_ext
  intro k
  apply L.bundle_ext
  intro s
  rw [defining_apply,map_add,contragredient_apply,cup_apply,cup_apply,
    apply_ite (L.component s),map_zero,cup_apply,insert_apply,insert_apply,
    insert_apply,insert_apply]
  by_cases h : i = k <;> by_cases e : j = s <;> simp only [h,e,ite_true,ite_false,
    sub_add_cancel,sub_zero,add_zero]
  all_goals split <;> simp <;> exact fun hi ↦ (h hi.symm).elim

theorem cap_eqv (i j : Fin n) (w : L.contragredient.Bundle) :
    L.E i j (L.cap w) = L.cap (L.contragredient.defining.E i j w) := by
  rw [cap_apply,map_sum,cap_apply]
  symm
  trans ∑ k, (L.E i j (L.component k (L.contragredient.component k w)) -
    (if j = k then L.component i (L.contragredient.component k w) else 0) +
    (if i = k then L.component k (L.contragredient.component j w) else 0))
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [defining_apply,map_add,contragredient_apply,apply_ite (L.component k),map_zero]
  simp [sum_add_distrib,sum_sub_distrib]

end Space
end Upq.Angular
