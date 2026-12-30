import Upq.TwoDefining
import Upq.TensorColumn
import Upq.CofactorStep

/-! # Inserting a fixed label in one of two defining factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

def innerInsert (j : Fin n) : L.Bundle →ₗ[ℂ] L.defining.Bundle :=
  L.turn ∘ₗ L.defining.insertAt j

theorem innerInsert_entry (j : Fin n) (x : L.Bundle) (i : Fin n) :
    L.defining.component i (L.innerInsert j x) = L.insertAt j (L.component i x) := by
  apply L.bundle_ext
  intro k
  rw [innerInsert,comp_apply,turn_apply,L.defining.insert_apply,L.insert_apply]
  split <;> simp

end Space
namespace Order

def Starts (A : Order n) (j : Fin n) := ∃ l, A.labels = j :: l

theorem Starts.before (h : A.Starts j) (i : Fin n) : A.earlier j i ↔ i ≠ j := by
  obtain ⟨l,hl⟩ := h
  have hp := A.labels_sorted
  rw [hl,List.pairwise_cons] at hp
  constructor
  · rintro hi rfl; exact lt_irrefl _ hi
  · intro hi
    have hm := A.labels_all i
    rw [hl,List.mem_cons] at hm
    exact hp.1 i (hm.resolve_left hi)

theorem Starts.none (h : A.Starts j) (i : Fin n) : ¬ A.earlier i j := by
  by_cases hi : i = j
  · subst i; exact lt_irrefl _
  exact lt_asymm ((h.before i).mpr hi)

theorem Starts.inner_down (h : A.Starts j) (u : Weight n) (z : ℝ) (x : L.Bundle) :
    A.down L.defining u z (L.innerInsert j x) = L.innerInsert j (A.down L u z x) := by
  apply L.defining.bundle_ext
  intro i
  rw [down_apply,innerInsert_entry,innerInsert_entry,down_apply,map_sub,map_smul,
    ← sum_filter,← sum_filter,map_sum]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hij : i ≠ j := by rintro rfl; exact h.none k (mem_filter.mp hk).2
  rw [innerInsert_entry,insert_action,if_neg hij,add_zero]

end Order
end Upq.Angular
