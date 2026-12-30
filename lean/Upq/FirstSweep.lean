import Upq.TailCrossings

/-! # The first sweep when the new label comes first in both orders -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable (A) (x : Row)

@[simp] theorem prepend_label_succ (i : Fin n) :
    (A.prepend x 0).σ i.succ = (A.σ i).succ := by simpa using A.prepend_old_label x 0 i

theorem after_first : after (0 : Fin (n+1)) = (List.finRange n).map Fin.succ := by
  rw [after,List.finRange_succ,List.filter_cons,List.filter_map]
  simp [Function.comp_def]

theorem after_succ (i : Fin n) : after i.succ = (after i).map Fin.succ := by
  rw [after,List.finRange_succ,List.filter_cons,List.filter_map,after]
  simp [Function.comp_def]

theorem sweep_succ (i : Fin n) :
    (A.prepend x 0).sweep i.succ = (A.sweep i).map Crossing.liftTail := by
  unfold sweep
  rw [after_succ,← List.map_reverse,List.map_append,List.map_map,List.map_map,
    List.map_map,List.map_map]
  congr 2 <;> funext j <;> simp [Crossing.liftTail,outward,inward,ν]

theorem first_word :
    (A.prepend x 0).word = (A.prepend x 0).sweep 0 ++ A.word.map Crossing.liftTail := by
  rw [word,List.finRange_succ,List.flatMap_cons,List.flatMap_map,word,List.map_flatMap]
  simp only [sweep_succ]

end Order
end Upq.Angular
