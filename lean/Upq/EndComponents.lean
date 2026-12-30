import Upq.CompactK

/-! # Extreme components of a triangular system in radial order -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Order
variable {x : L.Bundle} {z : ℝ} {b : ℤ} {μ : ℂ}
open scoped Classical

def FirstSupport (A : Order n) (L : Space n) (x : L.Bundle) (i : Fin n) :=
  L.component i x ≠ 0 ∧ ∀ j, A.earlier j i → L.component j x = 0

def LastSupport (A : Order n) (L : Space n) (x : L.Bundle) (i : Fin n) :=
  L.component i x ≠ 0 ∧ ∀ j, A.earlier i j → L.component j x = 0

theorem first_support (A : Order n) (hn : x ≠ 0) : ∃ i, A.FirstSupport L x i := by
  obtain ⟨i,hi,hm⟩ := exists_min_image _ A.σ.symm (support_nonempty L hn)
  refine ⟨i,(mem_filter.mp hi).2,fun j hj ↦ ?_⟩
  by_contra hv
  exact (hm _ (mem_filter.mpr ⟨mem_univ _,hv⟩)).not_gt hj

theorem last_support (A : Order n) (hn : x ≠ 0) : ∃ i, A.LastSupport L x i := by
  obtain ⟨i,hi,hm⟩ := exists_max_image _ A.σ.symm (support_nonempty L hn)
  refine ⟨i,(mem_filter.mp hi).2,fun j hj ↦ ?_⟩
  by_contra hv
  exact (hm _ (mem_filter.mpr ⟨mem_univ _,hv⟩)).not_gt hj

theorem down_at {i} (h : ∀ j, A.earlier j i → L.component j x = 0) (u : Fin n → ℤ) (z : ℝ) :
    L.component i (A.down L u z x) = ((z:ℂ)-u i) • L.component i x := by
  rw [down_apply,sub_eq_self]
  apply sum_eq_zero
  intro j _
  split
  · rename_i hj
    rw [h j hj,map_zero]
  · rfl

theorem up_at {i} (h : ∀ j, A.earlier i j → L.component j x = 0) (u : Fin n → ℤ) (z : ℝ) :
    L.component i (A.up L u z x) = ((z:ℂ)-u i) • L.component i x := by
  rw [up_apply,sub_eq_self]
  apply sum_eq_zero
  intro j _
  split
  · rename_i hj
    rw [h j hj,map_zero]
  · rfl

theorem down_eigen (hn : x ≠ 0) {u : Fin n → ℤ} (he : A.down L u z x = μ • x) :
    ∃ i, (z:ℂ)-u i = μ := by
  obtain ⟨i,hi,h⟩ := first_support A hn
  have e := congrArg (L.component i) he
  rw [down_at h,map_smul] at e
  exact ⟨i,smul_left_injective ℂ hi e⟩

end Order
end Upq.Angular
