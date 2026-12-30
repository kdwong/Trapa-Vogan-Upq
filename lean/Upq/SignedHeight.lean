import ClassicalFPP.SectionSevenChamber
import Upq.SignedRanking

/-! # A bounded integer increasing under elementary sorting steps -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {u v : Weight n} {σ : Perm (Fin n)} {D : Rows}


def height (A : Order n) (σ : Perm (Fin n)) (u v : Weight n) : ℤ :=
  ClassicalFPP.SectionSeven.Diagram.height (fun i ↦ A.priority u v (σ i))

def heightBound (A : Order n) : ℤ := n * ∑ i, (n:ℤ) * (A.row i).diameter

theorem Endpoints.bound (h : A.Endpoints u v) (σ : Perm (Fin n)) :
    A.height σ u v ≤ A.heightBound := by
  rw [heightBound,← Equiv.sum_comp σ,Finset.mul_sum,height,ClassicalFPP.SectionSeven.Diagram.height]
  apply Finset.sum_le_sum
  intro i _
  have hv := (A.row (σ i)).valid
  have he : u (σ i) - v (σ i) ≤ (A.row (σ i)).diameter := by
    unfold Row.diameter
    rcases h (σ i) with ⟨a,b⟩|⟨a,b⟩ <;> omega
  have hp := mul_le_mul_of_nonneg_left he (Int.natCast_nonneg n)
  have hn : 0 ≤ (n:ℤ) * (A.row (σ i)).diameter :=
    mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr hv)
  exact (mul_le_mul_of_nonneg_left (show A.priority u v (σ i) ≤ _ from
    (sub_le_self _ (Int.natCast_nonneg _)).trans hp) (show 0 ≤ (n:ℤ)-i.val by omega)).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (Int.natCast_nonneg _)) hn)

theorem height_swap {i j : Fin n} (hij : i < j)
    (hh : A.priority u v (σ i) < A.priority u v (σ j)) :
    A.height σ u v < A.height (σ * swap i j) u v := by
  have he : (fun k ↦ A.priority u v ((σ * swap i j) k)) =
      ClassicalFPP.SectionSeven.reflectPair i j 1 (fun k ↦ A.priority u v (σ k)) := by
    funext k
    simp only [Perm.mul_apply,swap_apply_def,ClassicalFPP.SectionSeven.reflectPair,one_mul]
    split_ifs <;> rfl
  unfold height
  rw [he]
  exact ClassicalFPP.SectionSeven.Diagram.height_lt hij (.inl rfl) _ (by simpa only [one_mul] using hh)

theorem height_change {i : Fin n} (hv : u i < v i) :
    A.height σ u v < A.height σ (Function.update u i (v i)) (Function.update v i (u i)) := by
  unfold height ClassicalFPP.SectionSeven.Diagram.height
  apply sum_lt_sum
  · intro k _
    apply mul_le_mul_of_nonneg_left _ (by omega)
    unfold priority
    refine sub_le_sub ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg n)
    by_cases hk : σ k = i
    · rw [hk,Function.update_self,Function.update_self]; omega
    · rw [Function.update_of_ne hk,Function.update_of_ne hk]
  · refine ⟨σ.symm i,mem_univ _,?_⟩
    apply mul_lt_mul_of_pos_left _ (by omega)
    simp only [apply_symm_apply,priority,Function.update_self]
    have := i.isLt
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left (by omega) (by omega)) _

end Upq.Angular.Order
