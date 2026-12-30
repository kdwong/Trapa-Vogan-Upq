import Upq.VolumeEntry

/-! # Tensor entries of the first linear factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}
open Function

theorem switch_first (a : Indices (d+1) n) (k : Fin d) :
    Fin.cons (a k.succ) (update (Fin.tail a) k (a 0)) = a ∘ swap 0 k.succ := by
  funext b
  cases b using Fin.cases with
  | zero => simp
  | succ b =>
    by_cases hb : b = k
    · subst b; simp
    · rw [Function.comp_apply,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.not.mpr hb),
        Fin.cons_succ,update_of_ne hb]
      rfl

theorem update_first (a : Indices (d+1) n) (j : Fin n) :
    Fin.cons j (Fin.tail a) = update a 0 j := by
  funext b
  cases b using Fin.cases with
  | zero => simp
  | succ b => rw [Fin.cons_succ,update_of_ne (Fin.succ_ne_zero _)]; rfl

theorem auxiliary_entry (L : Space n) (a : Indices (d+1) n) (x : (L.power (d+1)).V)
    {j : Fin n} (hj : j ≠ a 0) :
    L.entry (Fin.tail a) ((L.power d).E j (a 0) ((L.power d).component j x)) =
    L.E j (a 0) (L.entry (update a 0 j) x) +
    ∑ k, if j = a k then L.entry (a ∘ swap 0 k) x else 0 := by
  rw [L.entry_unit,← update_first,L.entry_cons,Fin.sum_univ_succ,if_neg hj,zero_add]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  change (if j = a k.succ then _ else _) = _
  split
  · rename_i he
    rw [he,← L.entry_cons,switch_first]
  · rfl

theorem down_entry (A : Order n) (L : Space n) (u : Weight n) (a : Indices (d+1) n)
    (z : ℝ) (x : (L.power (d+1)).V) :
    L.entry a (A.down (L.power d) u z x) = ((z:ℂ)-u (a 0)) • L.entry a x -
      ∑ j with A.earlier j (a 0), (L.E j (a 0) (L.entry (update a 0 j) x) +
        ∑ k, if j = a k then L.entry (a ∘ swap 0 k) x else 0) := by
  rw [entry_next,down_apply,← sum_filter,map_sub,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ auxiliary_entry L a x ?_
  intro he
  subst j
  exact lt_irrefl _ (mem_filter.mp hj).2

end Order
end Upq.Angular
