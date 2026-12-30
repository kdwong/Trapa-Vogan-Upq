import Upq.LinkRelations

/-! # Equivariance of the contraction operators -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

theorem link_zero_equiv (i j : Fin n) (v : (L.carried (d+1)).V) :
    (L.carried (d+1)).E i j (L.link 0 v) =
    L.link 0 ((L.carried (d+1)).E i j v) := by
  apply L.pair_inj
  rw [← pair_equiv,link_first,link_first,← pair_equiv,tracePair,comp_apply,comp_apply,
    cup_eqv,cap_eqv]

theorem link_equiv (k : Fin d) (i j : Fin n) (v : (L.carried d).V) :
    (L.carried d).E i j (L.link k v) = L.link k ((L.carried d).E i j v) := by
  cases d with
  | zero => exact k.elim0
  | succ d =>
    apply (L.contragredient.permuteFactors (swap 0 k)).injective
    change L.contragredient.shuffle (swap 0 k) _ = L.contragredient.shuffle (swap 0 k) _
    rw [← shuffle_equiv,link_shuffle,link_shuffle,swap_apply_right,
      ← shuffle_equiv,link_zero_equiv]

theorem link_weight (k : Fin d) {v : (L.carried d).V} (hv : v ∈ (L.carried d).weight γ) :
    L.link k v ∈ (L.carried d).weight γ := map_weight _ (L.link_equiv k) hv

theorem link_succ (k : Fin d) (v : (L.carried (d+1)).V) :
    L.link k.succ v = (L.carried d).tensorMap (L.carried d) (L.link k) v := by
  apply (L.carried d).bundle_ext
  intro i
  apply L.contragredient.entries_ext
  intro a
  rw [tensor_component,← entry_cons,link_entry,Fin.cons_succ,link_entry]
  apply congrArg (L.insertAt (a k))
  apply sum_congr rfl
  intro j _
  rw [entry_next,Fin.tail_update_succ,Fin.tail_cons,
    Function.update_of_ne (Fin.succ_ne_zero _).symm,Fin.cons_zero]

end Space
end Upq.Angular
