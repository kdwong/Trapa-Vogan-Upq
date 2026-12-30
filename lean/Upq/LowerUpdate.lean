import Upq.LowerSymmetric
import Upq.ColumnCasimir

/-! # Acting on a prescribed position in a product of lowerings -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}


theorem lower_update (hm : M.Rational) (i : Fin n) (a : Indices (d+1) n) (k : Fin (d+1)) :
    M.lowerWord (Function.update a k i) =
      M.E i.succ 0 * M.lowerWord (Fin.tail (a ∘ swap 0 k)) := by
  have he : (Function.update a k i) ∘ swap 0 k =
      Fin.cons i (Fin.tail (a ∘ swap 0 k)) := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Function.comp_apply,Function.update_of_ne,Fin.cons_succ]
      · rfl
      · exact fun h ↦ Fin.succ_ne_zero j ((swap 0 k).injective (h.trans (swap_apply_left 0 k).symm))
  rw [← lower_permute hm _ (swap 0 k),he,lower_cons]

theorem lower_extra (hm : M.Rational) (a : Indices (d+1) n) (y : M.V) :
    M.defining.lowerWord a (M.insertAt 0 y) =
      M.insertAt 0 (M.lowerWord a y) + ∑ k : Fin (d+1),
        M.insertAt (a k).succ (M.lowerWord (Fin.tail (a ∘ swap 0 k)) y) := by
  induction d with
  | zero =>
    rw [← Fin.cons_self_tail a,lower_cons,lower_cons,Module.End.mul_apply,Module.End.mul_apply,
      Fin.sum_univ_succ]
    simp [lowerWord,M.insert_action]
  | succ d ih =>
    generalize ht : Fin.tail a = c
    generalize hi : a 0 = i
    have ha : a = Fin.cons i c := by rw [← ht,← hi,Fin.cons_self_tail]
    rw [ha,lower_cons,lower_cons,Module.End.mul_apply,Module.End.mul_apply,ih,map_add,
      M.insert_action,if_pos rfl,map_sum,add_assoc,Fin.sum_univ_succ (n := d+1)]
    simp only [Fin.cons_zero,swap_self,Equiv.coe_refl,Function.comp_id,Fin.tail_cons,Fin.cons_succ,
      cons_first_swap,M.insert_action,if_neg (Fin.succ_ne_zero _).symm,add_zero,
      lower_update hm,Module.End.mul_apply]

end Upq.Angular.Space
