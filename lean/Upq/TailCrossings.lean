import Upq.RemovePosition
import Upq.PrependRow

/-! # The subword consisting of the old exchanges -/

namespace Upq.Angular.Order
variable {n : ℕ} (A : Order n) (x : Row) (k : Fin (n+1))

def Crossing.tailOnly (c : Crossing (n+1)) : Bool :=
  decide (c.i ≠ 0 ∧ c.j ≠ 0)

def Crossing.liftTail (c : Crossing n) : Crossing (n+1) :=
  ⟨c.i.succ,c.j.succ,c.x⟩

theorem tail_label (i : Fin (n+1)) : (A.prepend x k).σ i = 0 ↔ i = k :=
  ((A.prepend x k).σ.injective.eq_iff' (A.prepend_new_label x k))

theorem head_sweep : ((A.prepend x k).sweep k).filter Crossing.tailOnly = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  rcases List.mem_append.mp hc with hc|hc <;>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc <;>
    simp [Crossing.tailOnly,outward,inward]

theorem tail_sweep (i : Fin n) :
    ((A.prepend x k).sweep (k.succAbove i)).filter Crossing.tailOnly =
      (A.sweep i).map Crossing.liftTail := by
  have ho : Crossing.tailOnly ∘ (A.prepend x k).outward (k.succAbove i) = omitAt k := by
    funext j
    simp [Crossing.tailOnly,outward,omitAt,A.tail_label x k]
  have hi : Crossing.tailOnly ∘ (A.prepend x k).inward (k.succAbove i) = omitAt k := by
    funext j
    simp [Crossing.tailOnly,inward,omitAt,A.tail_label x k]
  unfold sweep
  rw [List.filter_append,List.filter_map,List.filter_map,ho,hi,List.filter_reverse,old_after,
    ← List.map_reverse,List.map_append,List.map_map,List.map_map,List.map_map,List.map_map]
  congr 2 <;> funext j <;> simp [outward,inward,Crossing.liftTail,ν]

theorem tail_word :
    (A.prepend x k).word.filter Crossing.tailOnly = A.word.map Crossing.liftTail := by
  rw [word,List.filter_flatMap,flatMap_omit k _ (A.head_sweep x k),
    old_order,List.flatMap_map,word,List.map_flatMap]
  simp only [tail_sweep]

end Upq.Angular.Order
