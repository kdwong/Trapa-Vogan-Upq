import Upq.Triangles

/-! # Invertibility away from the endpoints -/

noncomputable section
open Finset
open scoped Classical
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} (L : Space n) {z : ℝ}

theorem support_nonempty {x : L.Bundle} (hx : x ≠ 0) :
    (univ.filter (fun i ↦ L.component i x ≠ 0)).Nonempty := by
  by_contra hn
  apply hx
  apply L.bundle_ext
  intro i
  rw [map_zero]
  by_contra hi
  exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem U_injective (hz : ∀ i, z ≠ ((A.row i).u : ℝ)) :
    Function.Injective (A.U L z) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra h
  obtain ⟨i,hi,hm⟩ := exists_min_image _ A.σ.symm (support_nonempty L h)
  have he : (∑ j, if A.earlier j i then L.E j i (L.component j x) else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · rename_i hj
      have hj' : L.component j x = 0 := by
        by_contra hn
        exact (hm _ (mem_filter.mpr ⟨mem_univ _,hn⟩)).not_gt hj
      rw [hj',map_zero]
    · rfl
  have h₁ := congrArg (L.component i) hx
  rw [U,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    below_apply,he,add_zero,← sub_smul,map_zero] at h₁
  have hn : (z : ℂ) - (A.row i).u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hz i)
  exact (mem_filter.mp hi).2 ((smul_eq_zero.mp h₁).resolve_left hn)

theorem T_injective (hz : ∀ i, z ≠ ((A.row i).v : ℝ)) :
    Function.Injective (A.T L z) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra h
  obtain ⟨i,hi,hm⟩ := exists_max_image _ A.σ.symm (support_nonempty L h)
  have he : (∑ j, if A.earlier i j then L.E j i (L.component j x) else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · rename_i hj
      have hj' : L.component j x = 0 := by
        by_contra hn
        exact (hm _ (mem_filter.mpr ⟨mem_univ _,hn⟩)).not_gt hj
      rw [hj',map_zero]
    · rfl
  have h₁ := congrArg (L.component i) hx
  rw [T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    above_apply,he,add_zero,← sub_smul,map_zero] at h₁
  have hn : (z : ℂ) - (A.row i).v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hz i)
  exact (mem_filter.mp hi).2 ((smul_eq_zero.mp h₁).resolve_left hn)

theorem P_injective (hu : ∀ i, z ≠ ((A.row i).u : ℝ)) (hv : ∀ i, z ≠ ((A.row i).v : ℝ)) :
    Function.Injective (A.P L z) :=
  (U_injective L hu).comp (T_injective L hv)

end Upq.Angular.Order
