import Upq.FirstSpace
import Upq.MarkedFirst
import Upq.BelowPoint

/-! # Proposition 9.2, the first compact tests -/

namespace Upq.Angular.Opposition
open Multiset

theorem first_insert {mixed} : (signs mixed).FirstInsert := by
  intro x D he hb hp
  constructor
  · intro ht n A ha δ hd L hl
    obtain ⟨k,hk⟩ := A.prepend_sorted x ha (fun i ↦ hb _ (ha.1 ▸ A.mem_rows i))
    obtain ⟨M,hm,⟨F⟩⟩ := hl.extendHead (hd.bounded ha hb)
    have hd' := Order.front_subtract (x := x) hd hm.dominant k
    rw [Int.cast_add,Int.cast_one]
    exact (Order.first_adjoining ha hb hk F hl hm he hp).mp (first_auxiliary ht hk hd' hm)
  · intro hv
    refine tests_iff.mpr ?_
    intro n B hs ε hε M hm
    cases n with
    | zero =>
      have h := B.card _ hs
      simp at h
    | succ n =>
      obtain ⟨A,j,k,ha,rfl⟩ := Order.mark hs
      obtain ⟨ht,_,hr⟩ := Order.marked_first ha hb hs
      rw [Order.same_γ hs ht] at hε
      exact hr.nonnegative hm.rational.defining (Order.first_space ha ht he hb hp hv hε hm)

end Upq.Angular.Opposition
