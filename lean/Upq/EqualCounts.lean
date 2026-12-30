import Upq.UniformResidue
import Upq.SelectPortion
import Upq.Presentations

/-! # The necessary inequalities (51) of Lemma 9.4 -/

namespace Upq.Angular.Opposition

theorem equal_counts {mixed} : (signs mixed).EqualCounts := by
  intro D b h ht
  by_cases hd : D = 0
  · intro u _
    simp [capacity,hd]
  obtain ⟨A,ha⟩ := presentation D
  obtain ⟨j,hj,he⟩ := Order.last_block ha hd
  refine h.paired ?_ (fun _ hc ↦ uniform_odd ht ha h hj hc)
  intro s hs
  have hh := (all_count_bounds ht ha h.atMost hs j hj).1
  rwa [he] at hh

end Upq.Angular.Opposition
