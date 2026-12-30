import Upq.AppendRow

/-! # Preserving radial order on adjoining a first angular row -/

noncomputable section
namespace Upq.Angular
open Multiset
variable {n : ℕ}

def frontWeight (γ : Weight n) (b : ℤ) : Weight (n+1) :=
  Fin.cons (α := fun _ ↦ ℤ) b γ

@[simp] theorem front_old (γ : Weight n) (b : ℤ) (i : Fin n) :
    frontWeight γ b i.succ = γ i := by simp [frontWeight]

@[simp] theorem front_zero (γ : Weight n) (b : ℤ) :
    frontWeight γ b (0) = b := by simp [frontWeight]

theorem front_antitone {γ : Weight n} (ha : Antitone γ) {b : ℤ} (hb : ∀ i, γ i ≤ b) :
    Antitone (frontWeight γ b) := by
  intro i j h
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact le_rfl
  · simpa using hb _
  · exact False.elim ((Fin.succ_pos _).not_ge h)
  · simp only [front_old]
    exact ha (Fin.succ_le_succ_iff.mp h)

namespace Order
variable (A : Order n) (x : Row) (k : Fin (n+1))

def prepend : Order (n+1) where
  row := Fin.cons (α := fun _ ↦ Row) x A.row
  σ := (insertPerm A.σ k).trans (finRotate (n+1))

@[simp] theorem prepend_old (i : Fin n) : (A.prepend x k).row i.succ = A.row i := by
  simp [prepend]

@[simp] theorem prepend_zero : (A.prepend x k).row (0) = x := by simp [prepend]

@[simp] theorem prepend_γ : (A.prepend x k).γ = frontWeight A.γ x.γ := by
  funext i
  induction i using Fin.cases <;> simp [γ]

@[simp] theorem prepend_old_label (i : Fin n) :
    (A.prepend x k).σ (k.succAbove i) = (A.σ i).succ := by
  simp [prepend,insertPerm_old]

@[simp] theorem prepend_new_label : (A.prepend x k).σ k = 0 := by
  simp [prepend,insertPerm_new]

theorem prepend_earlier (i j : Fin n) :
    (A.prepend x k).earlier i.succ j.succ ↔ A.earlier i j := by
  have hs (i : Fin n) : (A.prepend x k).σ.symm i.succ = k.succAbove (A.σ.symm i) := by
    apply (A.prepend x k).σ.injective
    rw [Equiv.apply_symm_apply,prepend_old_label,Equiv.apply_symm_apply]
  simp only [earlier,hs,Fin.succAbove_lt_succAbove_iff]

theorem prepend_rows : (A.prepend x k).rows = x ::ₘ A.rows := by
  unfold rows
  rw [Fin.univ_succ n,Finset.cons_val,Finset.map_val,map_cons,map_map,prepend_zero]
  congr 2


theorem prepend_sorted {D : Rows} (ha : A.Presents D) (hb : ∀ i, A.γ i ≤ x.γ) :
    ∃ k, (A.prepend x k).Presents (x ::ₘ D) := by
  obtain ⟨k,hk⟩ := insertion_point ha.2.2 x.radius
  refine ⟨k,by rw [prepend_rows,ha.1],by rw [prepend_γ]; exact front_antitone ha.2.1 hb,?_⟩
  intro i j hij
  rcases k.eq_self_or_eq_succAbove i with hk₀|⟨i,hi⟩
  · rw [hk₀] at hij ⊢
    rcases k.eq_self_or_eq_succAbove j with hk₁|⟨j,hj⟩
    · rw [hk₁]
    · rw [hj] at hij ⊢
      simp only [Function.comp_apply,ν,prepend_new_label,prepend_old_label,prepend_old,prepend_zero]
      exact (hk _).2 (lt_of_le_of_ne hij (Fin.succAbove_ne _ _).symm)
  · rw [hi] at hij ⊢
    rcases k.eq_self_or_eq_succAbove j with hk₁|⟨j,hj⟩
    · rw [hk₁] at hij ⊢
      simp only [Function.comp_apply,ν,prepend_new_label,prepend_old_label,prepend_old,prepend_zero]
      exact (hk _).1 (lt_of_le_of_ne hij (Fin.succAbove_ne _ _))
    · rw [hj] at hij ⊢
      simp only [Function.comp_apply,ν,prepend_old_label,prepend_old]
      exact ha.2.2 (Fin.succAbove_le_succAbove_iff.mp hij)

end Order
end Upq.Angular
