import Upq.OrderedLists

/-! # Changing only the final exponent in an ordered principal series -/

noncomputable section
open Equiv
namespace Upq.Picture
open Angular Angular.Order
variable {n : ℕ} {s : Signed n} {i : Fin n} {x : ℝ}

theorem ordered_last (h : (indices (s ++ [(i,x)])).Perm (List.finRange n)) :
    ∃ (ν μ : Fin n → ℝ) (σ : Perm (Fin n)), (σ.symm i).val + 1 = n ∧ ν i = x ∧
      μ i = -ν i ∧ (∀ j, j ≠ i → μ j = ν j) ∧ ordered ν σ = s ++ [(i,x)] ∧
      ordered μ σ = s ++ [(i,-x)] := by
  have hm : indices (s ++ [(i,-x)]) = indices (s ++ [(i,x)]) := by
    simp [indices]
  obtain ⟨ν,σ,hσ⟩ := exists_ordered h
  obtain ⟨μ,τ,hτ⟩ := exists_ordered (hm.symm ▸ h :
    (indices (s ++ [(i,-x)])).Perm (List.finRange n))
  have he : τ.symm = σ.symm := by
    ext j
    rw [← ordered_pos μ τ,← ordered_pos ν σ,hτ,hσ,hm]
  have hh : τ = σ := by rw [← τ.symm_symm,he,Equiv.symm_symm]
  subst τ
  have hd := h.nodup_iff.mpr (List.nodup_finRange n)
  rw [indices,List.map_append,List.nodup_append] at hd
  have hi : i ∉ indices s := fun hi ↦ hd.2.2 i hi i (by simp) rfl
  have hν : ν i = x := (ordered_mem (σ := σ)).mp (by rw [hσ]; simp)
  refine ⟨ν,μ,σ,?_,hν,?_,?_,hσ,hτ⟩
  · have hl := h.length_eq
    unfold indices at hi
    rw [← ordered_pos ν σ,hσ,indices,List.map_append,List.idxOf_append_of_notMem hi]
    simpa [indices] using hl
  · rw [hν,← ordered_mem (σ := σ),hτ]
    simp
  intro j hj
  rw [← ordered_mem (σ := σ),hτ]
  have hv : (j,ν j) ∈ s ++ [(i,x)] := by rw [← hσ,ordered_mem]
  simpa [hj] using hv

end Upq.Picture
end
