import Upq.PairContraction

/-! # A contraction across a transposition -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

theorem pairCup_entry (p : (L.power d).V) (a : Indices (d+1) n) (k : Fin n) :
    L.component k (L.contragredient.entry a (L.pairCup d p)) =
    if a 0 = k then L.entry (Fin.tail a) p else 0 := by
  have he := L.front_entry (L.pairCup d p) (a 0) k (Fin.tail a)
  rw [Fin.cons_self_tail,show L.frontPair d (L.pairCup d p) = (L.power d).cup p from
    L.pair_undo _,cup_apply,insert_apply,apply_ite (L.entry _),map_zero] at he
  exact he.symm

theorem pairCap_entry (q : (L.carried (d+1)).V) (a : Indices d n) :
    L.entry a (L.pairCap d q) = ∑ k, L.component k (L.contragredient.entry (Fin.cons k a) q) := by
  rw [cap_peel,peel_entry,cap_apply]
  exact sum_congr rfl fun _ _ ↦ rfl

theorem cap_crossing (p : (L.power d).V) (i : Fin d) :
    L.pairCap d (L.contragredient.shuffle (swap 0 i.succ) (L.pairCup d p)) = p := by
  apply L.entries_ext
  intro a
  have he : (Fin.cons (a i) a : Indices (d+1) n) ∘ swap 0 i.succ = Fin.cons (a i) a := by
    funext j
    by_cases hj : j = 0
    · subst j; simp
    by_cases hk : j = i.succ
    · subst j; simp
    rw [Function.comp_apply,swap_apply_of_ne_of_ne hj hk]
  rw [pairCap_entry,sum_eq_single (a i)]
  · rw [entry_shuffle,he,pairCup_entry,Fin.cons_zero,if_pos rfl,Fin.tail_cons]
  · intro k _ hk
    rw [entry_shuffle,pairCup_entry,Function.comp_apply,swap_apply_left,Fin.cons_succ,if_neg hk.symm]
  · simp

end Space
end Upq.Angular
