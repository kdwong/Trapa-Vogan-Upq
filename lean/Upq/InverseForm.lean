import Upq.Compression

/-! # The inverse form on a subspace of the image -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {U : Module.End ℂ V} {M : Submodule ℂ V}

omit [FiniteDimensional ℂ V] in
theorem section_over (hr : M ≤ U.range) :
    ∃ f : M →ₗ[ℂ] V, ∀ x : M, U (f x) = x.val := by
  obtain ⟨g,hg⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  refine ⟨g ∘ₗ Submodule.inclusion hr,?_⟩
  intro x
  exact congrArg Subtype.val (LinearMap.congr_fun hg (Submodule.inclusion hr x))

theorem inverse_form (hu : U.IsPositive) (hr : M ≤ U.range) :
    ∃ (f : M →ₗ[ℂ] V) (A : M ≃ₗ[ℂ] M), (∀ x : M, U (f x) = x.val) ∧
      A.toLinearMap.IsPositive ∧ ∀ x, A x = adjoint M.subtype (f x) := by
  obtain ⟨f,hf⟩ := section_over hr
  let B := adjoint M.subtype ∘ₗ f
  have hform (x y : M) : ⟪B x,y⟫_ℂ = ⟪U (f x),f y⟫_ℂ := by
    rw [comp_apply,adjoint_inner_left,Submodule.subtype_apply,← hf y,hu.1]
  have hp : B.IsPositive := by
    refine ⟨?_,?_⟩
    · intro x y
      rw [hform,comp_apply,adjoint_inner_right,Submodule.subtype_apply,hf]
    · intro x
      rw [hform]
      exact hu.2 _
  have hi : Function.Injective B := by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hz : (⟪U (f x),f x⟫_ℂ).re = 0 := by
      rw [← hform,mem_ker.mp hx,inner_zero_left,Complex.zero_re]
    exact Subtype.ext ((hf x).symm.trans (null hu hz))
  let A := LinearEquiv.ofBijective B ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨f,A,hf,hp,fun _ ↦ rfl⟩

end Upq.Hermitian
