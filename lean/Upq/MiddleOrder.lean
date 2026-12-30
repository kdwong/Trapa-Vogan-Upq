import Upq.AdjoinAt
import Upq.Passage
import Upq.RemovePosition

/-! # Breaking the inducing order at an arbitrary marked row -/

noncomputable section
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {x : Row} {j k : Fin (n+1)} {D : Rows}

/-- The two intervals of radial labels on either side of the marked row. -/
theorem middle_order (h : (A.adjoinAt x j k).Presents D) :
    ∃ l r : List (Fin n), A.labels = l ++ r ∧
      (A.adjoinAt x j k).labels = l.map j.succAbove ++ j :: r.map j.succAbove ∧
      (∀ i ∈ l, x.radius ≤ A.ν i) ∧ ∀ i ∈ r, A.ν i ≤ x.radius := by
  obtain ⟨u,v,e⟩ := List.append_of_mem (List.mem_finRange k)
  have ho := List.pairwise_lt_finRange (n+1)
  rw [e,List.pairwise_append,List.pairwise_cons] at ho
  have hu (i) (hi : i ∈ u) : i < k := ho.2.2 i hi k List.mem_cons_self
  have hv := ho.2.1.1
  have he := old_order k
  rw [e,List.filter_append,List.filter_cons_of_neg (by simp [omitAt]),
    (List.filter_eq_self (p := omitAt k)).mpr (fun i hi ↦ decide_eq_true (hu i hi).ne),
    (List.filter_eq_self (p := omitAt k)).mpr (fun i hi ↦ decide_eq_true (hv i hi).ne')] at he
  obtain ⟨l,r,hlr,rfl,rfl⟩ := List.append_eq_map_iff.mp he
  refine ⟨l.map A.σ,r.map A.σ,by rw [labels,hlr,List.map_append],?_,?_,?_⟩
  · have hp : (A.adjoinAt x j k).σ ∘ k.succAbove = j.succAbove ∘ A.σ :=
      funext (A.adjoin_labels x j k)
    rw [labels,e,List.map_append,List.map_cons,adjoin_label]
    simp only [List.map_map,hp]
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    have hf := h.2.2 (hu (k.succAbove a) (List.mem_map_of_mem ha)).le
    simpa only [Function.comp_apply,adjoin_labels,adjoin_label,ν,adjoin_old,adjoin_new] using hf
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    have hf := h.2.2 (hv (k.succAbove a) (List.mem_map_of_mem ha)).le
    simpa only [Function.comp_apply,adjoin_labels,adjoin_label,ν,adjoin_old,adjoin_new] using hf

end Upq.Angular.Order
