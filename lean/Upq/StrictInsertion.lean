import Upq.InsertedSpace
import Upq.MarkedFirst
import Upq.InsertNecessary

/-! # Sufficiency for the separated row in Proposition 9.2 -/

namespace Upq.Angular.Opposition
open Multiset

theorem strict_insertion : StrictInsertion := by
  intro x D he hr hp hq n B hs M hm
  cases n with
  | zero =>
    have h := B.card _ hs
    simp at h
  | succ n =>
    obtain ⟨A,j,k,ha,rfl⟩ := Order.mark hs
    have hb : AtMost x.γ D := fun y hy ↦ (he.1 y hy).le
    obtain ⟨ht,_,hπ⟩ := Order.marked_first ha hb hs
    have hk : k = 0 := by
      by_contra hn
      obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hn
      let _ : NeZero n := ⟨by omega⟩
      have h := ht.2.2 (Fin.zero_le i.succ)
      have e : (A.prepend x i.succ).σ 0 = (A.σ 0).succ := by
        have e' := A.prepend_old_label x i.succ 0
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp)] at e'
        exact e'
      simp only [Function.comp_apply,Order.ν,Order.prepend_new_label,Order.prepend_zero,e,
        Order.prepend_old,Row.radius] at h
      have hh := hr _ (ha.1 ▸ A.mem_rows (A.σ 0))
      have : ((A.row (A.σ 0)).diameter:ℝ) < x.diameter := by exact_mod_cast hh
      linarith
    subst k
    apply hπ.nonnegative hm
    apply Order.nonnegative_of_simple hm
    intro L δ hl
    exact Order.inserted_space ha ht (fun i ↦ hb _ (ha.1 ▸ A.mem_rows i))
      (fun y hy ↦ (he.2 y hy).le) hp hq hl

end Upq.Angular.Opposition
