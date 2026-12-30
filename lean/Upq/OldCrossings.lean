import Upq.RemovePosition

/-! # The subword consisting of the old exchanges -/

namespace Upq.Angular.Order
variable {n : ℕ} (A : Order n) (x : Row) (k : Fin (n+1))

def Crossing.old (c : Crossing (n+1)) : Bool :=
  decide (c.i ≠ Fin.last n ∧ c.j ≠ Fin.last n)

def Crossing.includeOld (c : Crossing n) : Crossing (n+1) :=
  ⟨c.i.castSucc,c.j.castSucc,c.x⟩

theorem old_label (i : Fin (n+1)) : (A.append x k).σ i = Fin.last n ↔ i = k :=
  ((A.append x k).σ.injective.eq_iff' (A.append_new_label x k))

theorem new_sweep : ((A.append x k).sweep k).filter Crossing.old = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  rcases List.mem_append.mp hc with hc|hc <;>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc <;>
    simp [Crossing.old,outward,inward]

theorem old_sweep (i : Fin n) :
    ((A.append x k).sweep (k.succAbove i)).filter Crossing.old =
      (A.sweep i).map Crossing.includeOld := by
  have ho : Crossing.old ∘ (A.append x k).outward (k.succAbove i) = omitAt k := by
    funext j
    simp [Crossing.old,outward,omitAt,A.old_label x k]
  have hi : Crossing.old ∘ (A.append x k).inward (k.succAbove i) = omitAt k := by
    funext j
    simp [Crossing.old,inward,omitAt,A.old_label x k]
  unfold sweep
  rw [List.filter_append,List.filter_map,List.filter_map,ho,hi,List.filter_reverse,old_after,
    ← List.map_reverse,List.map_append,List.map_map,List.map_map,List.map_map,List.map_map]
  congr 2 <;> funext j <;> simp [outward,inward,Crossing.includeOld,ν]

theorem old_word :
    (A.append x k).word.filter Crossing.old = A.word.map Crossing.includeOld := by
  rw [word,List.filter_flatMap,flatMap_omit k _ (A.new_sweep x k),
    old_order,List.flatMap_map,word,List.map_flatMap]
  simp only [old_sweep]

end Upq.Angular.Order
