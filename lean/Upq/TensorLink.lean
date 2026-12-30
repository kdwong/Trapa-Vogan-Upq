import Upq.FirstPair
import Upq.Position

/-! # Contraction and reinsertion in a specified defining position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

def link (i : Fin d) : Module.End ℂ (L.carried d).V :=
  L.contragredient.fill fun a ↦ L.insertAt (a i) ∘ₗ
    ∑ k, L.component k ∘ₗ L.contragredient.entry (Function.update a i k)

theorem link_entry (i : Fin d) (v : (L.carried d).V) (a : Indices d n) :
    L.contragredient.entry a (L.link i v) =
    L.insertAt (a i) (∑ k, L.component k (L.contragredient.entry (Function.update a i k) v)) := by
  rw [link,entry_fill,comp_apply,LinearMap.sum_apply]
  rfl

theorem link_shuffle (σ : Perm (Fin d)) (i : Fin d) (v : (L.carried d).V) :
    L.contragredient.shuffle σ (L.link i v) = L.link (σ i) (L.contragredient.shuffle σ v) := by
  apply L.contragredient.entries_ext
  intro a
  rw [entry_shuffle,link_entry,link_entry]
  apply congrArg (L.insertAt (a (σ i)))
  apply sum_congr rfl
  intro k _
  rw [entry_shuffle,Function.update_comp_eq_of_injective _ σ.injective]

theorem link_first (v : (L.carried (d+1)).V) :
    L.frontPair d (L.link 0 v) = (L.power d).tracePair (L.frontPair d v) := by
  apply (L.power d).contragredient.bundle_ext
  intro i
  apply (L.power d).bundle_ext
  intro j
  apply L.entries_ext
  intro a
  rw [front_entry,link_entry,Fin.cons_zero,insert_apply,tracePair,comp_apply,cup_apply,
    insert_apply,apply_ite (L.entry a),map_zero,cap_apply,map_sum]
  split
  · apply sum_congr rfl
    intro k _
    have he : Function.update (Fin.cons i a : Indices (d+1) n) 0 k = Fin.cons k a := by
      funext s
      cases s using Fin.cases <;> simp
    rw [he,front_entry]
  · rfl

end Space
end Upq.Angular
