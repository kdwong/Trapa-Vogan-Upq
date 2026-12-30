import Upq.Rebase

/-! # The contribution of the other defining factors to the split Casimir -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}

namespace Space

theorem cons_first_swap (i : Fin n) (a : Indices d n) (k : Fin d) :
    (Fin.cons i a : Indices (d+1) n) ∘ swap 0 k.succ =
      Fin.cons (a k) (Function.update a k i) := by
  funext j
  induction j using Fin.cases with
  | zero => simp
  | succ j =>
    by_cases h : j = k
    · subst j; simp
    rw [Function.comp_apply,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      ((Fin.succ_injective _).ne h),Fin.cons_succ,Fin.cons_succ,Function.update_of_ne h]

variable (L)
theorem column_omega (a : Indices d n) (x : (L.power (d+1)).V) :
    L.column a (Order.omegaF (L.power d) x) =
      Order.omegaF L (L.column a x) +
        ∑ k : Fin d, L.column a (L.shuffle (swap 0 k.succ) x) := by
  apply L.bundle_ext
  intro i
  rw [column_apply,L.entry_cons,Order.casimir_apply,map_sum,map_add,Order.casimir_apply,map_sum]
  have h (k : Fin d) : L.component i (L.column a (L.shuffle (swap 0 k.succ) x)) =
      L.entry (Function.update a k i) ((L.power d).component (a k) x) := by
    rw [column_apply,entry_shuffle,cons_first_swap,entry_cons]
  simp only [entry_unit,h,sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp

theorem peel_K (b : ℤ) (x : (L.power (d+1)).V) :
    L.peel L.defining (L.K b) d x = L.rebase d ((L.power d).K b x +
      ∑ k : Fin d, L.shuffle (swap 0 k.succ) x) := by
  apply L.defining.entries_ext
  intro a
  rw [rebase_entry,peel_entry,map_add,map_sum,K_apply,K_apply,map_sub,map_smul,column_omega]
  abel

end Space
end Upq.Angular
