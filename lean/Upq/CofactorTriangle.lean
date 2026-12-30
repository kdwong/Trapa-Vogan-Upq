import Upq.CofactorStep

/-! # Elimination over an arbitrary inducing order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L u) (t : ℝ)

theorem eliminate_list (x : L.Bundle) (l : List (Fin n)) (hl : l.Pairwise A.earlier)
    (y : L.Bundle) (h₁ : ∀ i ∈ l, L.component i y = L.component i (A.down L u t x))
    (h₂ : ∀ i ∉ l, L.component i y = L.component i x) :
    A.eliminateList L u t l y = (l.map (fun i ↦ (t:ℂ) - u i)).prod • x := by
  induction l generalizing x y with
  | nil =>
    simp only [eliminateList,Module.End.one_apply,List.map_nil,List.prod_nil,one_smul]
    exact L.bundle_ext fun i ↦ h₂ i (by simp)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    rw [eliminateList,Module.End.mul_apply,List.map_cons,List.prod_cons,mul_comm,← smul_smul]
    apply ih _ hl
    · intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact lt_irrefl _ (hi _ hj)
      rw [eliminate_other _ _ _ _ hji,h₁ j (List.mem_cons_of_mem i hj),map_smul,map_smul]
    · intro j hj
      rw [map_smul]
      by_cases he : j = i
      · subst j
        rw [eliminate_self,h₁ i List.mem_cons_self,down_apply]
        have hp (j) (hji : A.earlier j i) : L.component j y = L.component j x := by
          apply h₂
          rintro hj
          rcases List.mem_cons.mp hj with rfl|hj
          · exact lt_irrefl _ hji
          · exact lt_asymm hji (hi _ hj)
        simp_rw [show ∀ j, (if A.earlier j i then L.E j i (L.component j y) else 0) =
            (if A.earlier j i then L.E j i (L.component j x) else 0) from
            fun j ↦ by split; rename_i h; rw [hp _ h]; rfl]
        exact sub_add_cancel _ _
      · rw [eliminate_other _ _ _ _ he,h₂ j (by simp [he,hj])]

theorem eliminate_down (x : L.Bundle) :
    A.eliminateList L u t A.labels (A.down L u t x) = (∏ i, ((t:ℂ) - u i)) • x := by
  rw [eliminate_list _ _ _ _ x _ A.labels_sorted _ (fun _ _ ↦ rfl)
    (fun i h ↦ (h (A.labels_all i)).elim),labels_product]

end Order
end Upq.Angular
