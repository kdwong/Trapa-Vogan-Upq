import Upq.RadialOrder
import Upq.Triangles

/-! # Preserving radial order on adjoining a last angular row -/

noncomputable section
namespace Upq.Angular
open Multiset
variable {n : ℕ}

def extendWeight (γ : Weight n) (b : ℤ) : Weight (n+1) :=
  Fin.snoc (α := fun _ ↦ ℤ) γ b

@[simp] theorem extend_old (γ : Weight n) (b : ℤ) (i : Fin n) :
    extendWeight γ b i.castSucc = γ i := by simp [extendWeight]

@[simp] theorem extend_last (γ : Weight n) (b : ℤ) :
    extendWeight γ b (Fin.last n) = b := by simp [extendWeight]

theorem extend_antitone {γ : Weight n} (ha : Antitone γ) {b : ℤ} (hb : ∀ i, b ≤ γ i) :
    Antitone (extendWeight γ b) := by
  intro i j h
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact le_rfl
  · exact False.elim ((Fin.castSucc_lt_last _).not_ge h)
  · simpa using hb _
  · simp only [extend_old]
    exact ha (Fin.castSucc_le_castSucc_iff.mp h)

namespace Order
variable (A : Order n) (x : Row) (k : Fin (n+1))

def append : Order (n+1) where
  row := Fin.snoc (α := fun _ ↦ Row) A.row x
  σ := insertPerm A.σ k

@[simp] theorem append_old (i : Fin n) : (A.append x k).row i.castSucc = A.row i := by
  simp [append]

@[simp] theorem append_last : (A.append x k).row (Fin.last n) = x := by simp [append]

@[simp] theorem append_γ : (A.append x k).γ = extendWeight A.γ x.γ := by
  funext i
  induction i using Fin.lastCases <;> simp [γ]

@[simp] theorem append_old_label (i : Fin n) :
    (A.append x k).σ (k.succAbove i) = (A.σ i).castSucc := insertPerm_old _ _ _

@[simp] theorem append_new_label : (A.append x k).σ k = Fin.last n := insertPerm_new _ _

theorem append_earlier (i j : Fin n) :
    (A.append x k).earlier i.castSucc j.castSucc ↔ A.earlier i j := by
  simp only [earlier,append,insertPerm_old_symm,Fin.succAbove_lt_succAbove_iff]

theorem append_rows : (A.append x k).rows = x ::ₘ A.rows := by
  unfold rows
  rw [Fin.univ_castSuccEmb n,Finset.cons_val,Finset.map_val,map_cons,map_map,append_last]
  congr 2
  funext i
  exact A.append_old x k i

theorem mem_rows (i : Fin n) : A.row i ∈ A.rows :=
  Multiset.mem_map.mpr ⟨i,Finset.mem_univ_val i,rfl⟩

theorem append_sorted {D : Rows} (ha : A.Presents D) (hb : ∀ i, x.γ ≤ A.γ i) :
    ∃ k, (A.append x k).Presents (x ::ₘ D) := by
  obtain ⟨k,hk⟩ := insertion_point ha.2.2 x.radius
  refine ⟨k,by rw [append_rows,ha.1],by rw [append_γ]; exact extend_antitone ha.2.1 hb,?_⟩
  intro i j hij
  rcases k.eq_self_or_eq_succAbove i with hk₀|⟨i,hi⟩
  · rw [hk₀] at hij ⊢
    rcases k.eq_self_or_eq_succAbove j with hk₁|⟨j,hj⟩
    · rw [hk₁]
    · rw [hj] at hij ⊢
      simp only [Function.comp_apply,ν,append_new_label,append_old_label,append_old,append_last]
      exact (hk _).2 (lt_of_le_of_ne hij (Fin.succAbove_ne _ _).symm)
  · rw [hi] at hij ⊢
    rcases k.eq_self_or_eq_succAbove j with hk₁|⟨j,hj⟩
    · rw [hk₁] at hij ⊢
      simp only [Function.comp_apply,ν,append_new_label,append_old_label,append_old,append_last]
      exact (hk _).1 (lt_of_le_of_ne hij (Fin.succAbove_ne _ _))
    · rw [hj] at hij ⊢
      simp only [Function.comp_apply,ν,append_old_label,append_old]
      exact ha.2.2 (Fin.succAbove_le_succAbove_iff.mp hij)

end Order
end Upq.Angular
