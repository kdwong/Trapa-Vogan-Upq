import Upq.SignedOrders

/-! # The complete path for the opposition operator -/

namespace Upq.Angular.Order
variable {n : ℕ} (A : Order n)

theorem tail_path (p : Signed n) (s : List (Fin n)) (ho : s.Pairwise (· < ·))
    (ht : ∀ i ∈ s, after i = s.filter (fun j ↦ decide (i < j))) :
    Route (p ++ s.map A.pos) (p ++ s.map A.neg) (s.flatMap A.sweep) := by
  induction s generalizing p with
  | nil => exact Route.nil _
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.pairwise_cons.mp ho
    have ha : after i = s := by
      rw [ht i List.mem_cons_self,List.filter_cons_of_neg (by simp)]
      exact List.filter_eq_self.mpr (fun j hj ↦ decide_eq_true (hi j hj))
    have hh (j) (hj : j ∈ s) : after j = s.filter (fun k ↦ decide (j < k)) := by
      rw [ht j (List.mem_cons_of_mem i hj)]
      exact List.filter_cons_of_neg (by simp [(hi j hj).not_gt])
    have h₁ := A.turn_past p i s
    have h₂ := ih (p ++ [A.neg i]) hs hh
    simp only [List.append_assoc,List.singleton_append] at h₂
    rw [List.flatMap_cons,sweep,ha,List.map_cons,List.map_cons]
    exact h₁.join h₂

theorem path : Route A.start A.finish A.word :=
  A.tail_path [] _ (List.pairwise_lt_finRange _) (fun _ _ ↦ rfl)

theorem start_indices : indices A.start = (List.finRange n).map A.σ := by
  rw [indices,start,List.map_map]
  rfl

theorem start_nodup : (indices A.start).Nodup := by
  rw [start_indices]
  exact (List.nodup_finRange n).map A.σ.injective

end Upq.Angular.Order
