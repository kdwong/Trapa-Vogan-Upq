import Upq.RadialBlocks

/-! # Extreme nonzero components in the radial order -/

noncomputable section
open LinearMap Finset
open scoped Classical
namespace Upq.Angular.Order
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Order n} {π : Fin n → Module.End ℂ V} {D : Module.End ℂ V}
    {d : Fin n → ℝ} {f : V →ₗ[ℂ] ℂ}

def FirstBlock (A : Order n) (π : Fin n → Module.End ℂ V) (f : V →ₗ[ℂ] ℂ) (i : Fin n) :=
  (∃ x, f (π i x) ≠ 0) ∧ ∀ j, A.earlier j i → ∀ x, f (π j x) = 0

theorem first_block (A : Order n) (h : Resolution π) (hf : f ≠ 0) :
    ∃ i, A.FirstBlock π f i := by
  let s := univ.filter (fun i ↦ ∃ x, f (π i x) ≠ 0)
  have hs : s.Nonempty := by
    by_contra hn
    apply hf
    apply LinearMap.ext
    intro x
    calc
      _ = ∑ i, f (π i x) := by rw [← map_sum,h.total]
      _ = 0 := sum_eq_zero fun i hi ↦ by
        by_contra he
        exact hn ⟨i,mem_filter.mpr ⟨hi,x,he⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image s A.σ.symm hs
  refine ⟨i,(mem_filter.mp hi).2,fun j hj x ↦ ?_⟩
  by_contra he
  exact (hm _ (mem_filter.mpr ⟨mem_univ _,x,he⟩)).not_gt hj

theorem BlockUpper.dual_at (b : A.BlockUpper π D d) (h : Resolution π)
    {i : Fin n} (hv : ∀ j, A.earlier j i → ∀ x, f (π j x) = 0) (x : V) :
    f (D (π i x)) = (d i:ℂ)*f (π i x) := by
  calc
    _ = ∑ j, f (π j (D (π i x))) := by rw [← map_sum,h.total]
    _ = f (π i (D (π i x))) := by
      apply sum_eq_single i
      · intro j _ hne
        rcases lt_or_gt_of_ne (A.σ.symm.injective.ne hne) with hji|hij
        · exact hv j hji _
        · rw [b.zero hij,map_zero]
      · simp
    _ = _ := by rw [b.diag,map_smul,smul_eq_mul]

theorem BlockUpper.surjective [FiniteDimensional ℂ V] (b : A.BlockUpper π D d)
    (h : Resolution π) (z : ℝ) (hz : ∀ i, z ≠ d i) :
    Function.Surjective ⇑((z:ℂ) • (1 : Module.End ℂ V) - D) := by
  apply LinearMap.surjective_of_injective
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  have hs : (univ.filter (fun i ↦ π i x ≠ 0)).Nonempty := by
    by_contra he
    exact hn (h.ext fun i ↦ by
      rw [map_zero]
      by_contra h₀
      exact he ⟨i,mem_filter.mpr ⟨mem_univ i,h₀⟩⟩)
  obtain ⟨i,hi,hm⟩ := exists_max_image _ A.σ.symm hs
  have hd : π i (D x) = (d i:ℂ) • π i x := by
    calc
      _ = ∑ j, π i (D (π j x)) := by rw [← map_sum,← map_sum,h.total]
      _ = π i (D (π i x)) := by
        apply sum_eq_single i
        · intro j _ hne
          rcases lt_or_gt_of_ne (A.σ.symm.injective.ne hne) with hji|hij
          · exact b.zero hji _
          · have he : π j x = 0 := by
              by_contra h₀
              exact (hm j (mem_filter.mpr ⟨mem_univ j,h₀⟩)).not_gt hij
            rw [he,map_zero,map_zero]
        · simp
      _ = _ := b.diag i x
  have he := congrArg (π i) hx
  rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    hd,map_zero] at he
  exact hz i (Complex.ofReal_injective (smul_left_injective ℂ
    (mem_filter.mp hi).2 (sub_eq_zero.mp he)))

end Upq.Angular.Order
