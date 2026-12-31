import Upq.CompactRoots

/-! # The total weight of a simple factor -/

noncomputable section
open LinearMap Finset
namespace Upq.Angular
variable {n a b : ℕ}

theorem box_sum (i : Fin a) : ∑ j, box i j = 1 := by simp [box]
theorem shift_sum (α : Weight a) (i j : Fin a) :
    ∑ k, (α + box i - box j) k = ∑ k, α k := by
  simp only [Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib,box_sum,add_sub_cancel_right]

/-- The span of weight vectors with the prescribed total weight is stable
under all matrix units. -/
theorem Space.Simple.fixed_sum {L : Space a} {δ : Weight a} (hl : L.Simple δ) (u : L.V) :
    u ∈ Submodule.span ℂ {v | ∃ α : Weight a, v ∈ L.weight α ∧ ∑ i, α i = ∑ i, δ i} := by
  let P := Submodule.span ℂ {v | ∃ α : Weight a, v ∈ L.weight α ∧ ∑ i, α i = ∑ i, δ i}
  have hs : L.Stable P := by
    apply Space.Stable.span
    rintro i j v ⟨α,hα,he⟩
    exact Submodule.subset_span ⟨_,hl.rational.shift i j hα,(shift_sum α i j).trans he⟩
  obtain ⟨w,hw,h₀,_⟩ := hl.highest
  exact hl.mem_stable hs h₀ (Submodule.subset_span ⟨δ,hw,rfl⟩) u

end Upq.Angular
end
