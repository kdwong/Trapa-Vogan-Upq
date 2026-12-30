import Upq.BlockBound

/-! # Lemma 7.2. The count at a single lattice point -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
open Filter Topology
variable {s b : ℤ} {j : Fin n}

namespace Opposition
variable (ht : tests D) (ha : A.Presents D) (hb : AtMost b D) (hc : b+1 < 2*s)
include ht ha hb hc

theorem regular_block_iff :
    A.Everywhere s ↔ ∀ j, BlockEnd A.γ j →
      occurrences (A.initial j) s ≤ occurrences (A.initial j) (s-1) := by
  constructor
  · intro h j hj
    exact (all_count_bounds ht ha hb hc j hj).2 h
  intro h
  apply (Order.everywhere_iff ha).mpr
  rintro δ ⟨hd,j,rfl⟩ M hm w hw hk
  by_cases h₀ : w = 0
  · exact ⟨0,Submodule.zero_mem _,by simp [h₀]⟩
  have ht' (i) (hi : BlockEnd A.γ i) : CountBound True (A.initial i) s :=
    ⟨(all_count_bounds ht ha hb hc i hi).1,fun _ ↦ h i hi⟩
  exact (count_bound_iff ht ha hb hc hm hw hk h₀ (fun i _ ↦ ht' i)).mp
    (ht' j ((block_end_iff ha.2.1).mpr hd)) trivial

/-- Singularity is detected by equality at some complete angular block. -/
theorem lemma_7_2 :
    (∀ j, BlockEnd A.γ j →
      occurrences (A.initial j) s ≤ occurrences (A.initial j) (s-1) + 1) ∧
    (¬ A.Everywhere s ↔ ∃ j, BlockEnd A.γ j ∧
      occurrences (A.initial j) s = occurrences (A.initial j) (s-1) + 1) := by
  refine ⟨fun j hj ↦ (all_count_bounds ht ha hb hc j hj).1,?_⟩
  rw [regular_block_iff ht ha hb hc]
  constructor
  · intro h
    push Not at h
    obtain ⟨j,hj,h⟩ := h
    exact ⟨j,hj,le_antisymm (all_count_bounds ht ha hb hc j hj).1 h⟩
  · rintro ⟨j,hj,h⟩ h'
    have := h' j hj
    omega

theorem regular_cut_iff :
    A.Everywhere s ↔ ∀ L R, D = L+R → Cut L R → occurrences L s ≤ occurrences L (s-1) := by
  rw [regular_block_iff ht ha hb hc]
  constructor
  · intro h L R hd hcut
    by_cases hn : L = 0
    · simp [occurrences,hn]
    obtain ⟨j,hj,he⟩ := Order.cut_initial (A := A) (hd ▸ ha) hcut hn
    rw [← he]
    exact h j hj
  · intro h j hj
    obtain ⟨R,he,hcut⟩ := Order.split_initial ha hj
    exact h _ R he hcut

end Opposition
end Upq.Angular
