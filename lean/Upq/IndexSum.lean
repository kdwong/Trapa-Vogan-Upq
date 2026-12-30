import Upq.FallingEntry

/-! # Support of alternating tensors under triangular substitution -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}
open Function

def indexSum (A : Order n) (a : Indices d n) := ∑ k, (A.σ.symm (a k)).val

theorem indexSum_permute (A : Order n) (a : Indices d n) (σ : Perm (Fin d)) :
    A.indexSum (a ∘ σ) = A.indexSum a := Equiv.sum_comp σ (fun i ↦ (A.σ.symm (a i)).val)

theorem indexSum_lt (A : Order n) {a : Indices d n} {i : Fin d} {j : Fin n}
    (h : A.earlier j (a i)) : A.indexSum (update a i j) < A.indexSum a := by
  apply Finset.sum_lt_sum
  · intro k _
    by_cases e : k = i
    · subst k; rw [update_self]; exact Nat.le_of_lt h
    · rw [update_of_ne e]
  · exact ⟨i,mem_univ i,by rw [update_self]; exact h⟩

def AboveSum (A : Order n) (L : Space n) (b : ℕ) (x : (L.power d).V) :=
  ∀ a : Indices d n, A.indexSum a < b → L.entry a x = 0

theorem alternating_above (A : Order n) {x : (L.power n).V} (hs : L.Signed (d := n) (-1) x) :
    A.AboveSum L (d := n) (A.indexSum A.σ) x := by
  intro a h
  apply hs.repeated
  intro hi
  let σ := Equiv.ofBijective a (Finite.injective_iff_bijective.mp hi)
  have h₁ := A.indexSum_permute _root_.id σ
  have h₂ := A.indexSum_permute _root_.id A.σ
  exact h.ne (h₁.trans h₂.symm)

theorem AboveSum.line {b : ℕ} (h : A.AboveSum L (d := d+1) b x)
    (u : Weight n) (i : Fin (d+1)) (z : ℝ) :
    A.AboveSum L (d := d+1) b (A.line L u i z x) := by
  intro a ha
  rw [line_entry,h a ha,smul_zero,zero_sub,neg_eq_zero]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [h _ ((A.indexSum_lt (mem_filter.mp hj).2).trans ha),map_zero,zero_add]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [h _ (by rw [indexSum_permute]; exact ha)]
  simp

theorem AboveSum.sublines {b : ℕ} (h : A.AboveSum L (d := d+1) b x)
    (u : Weight n) (t : Fin (d+1) → ℝ) (l : List (Fin (d+1))) :
    A.AboveSum L (d := d+1) b (A.sublines L u t l x) := by
  induction l with
  | nil => exact h
  | cons i l ih => rw [sublines_apply]; exact ih.line _ _ _

end Order
end Upq.Angular
