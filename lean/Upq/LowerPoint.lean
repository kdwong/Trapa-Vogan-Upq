import Upq.EndpointSimple
import Upq.RelabelPolynomial
import Upq.MarkedFirst
import Upq.LeadingDeletion

/-! # Proposition 12.2 for the compact polynomial test -/

namespace Upq.Angular.Opposition
open Multiset

theorem lower_point {mixed} : (signs mixed).LowerPoint := by
  intro x D hb hD hp hP n B hs M hm
  cases n with
  | zero =>
    have h := B.card _ hs
    simp at h
  | succ n =>
    obtain ⟨A,j,k,ha,rfl⟩ := Order.mark hs
    obtain ⟨ht,_,hπ⟩ := Order.marked_first ha hb hs
    apply hπ.poly hm
    apply Order.poly_of_simple hm
    intro L δ hl
    exact Order.endpoint_simple ha (fun i ↦ hb _ (ha.1 ▸ A.mem_rows i)) ht hD hP hp hl

end Upq.Angular.Opposition
