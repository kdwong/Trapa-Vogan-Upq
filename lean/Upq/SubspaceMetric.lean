import Upq.Compression

/-! # Hermitian forms restricted to an invariant subspace -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Submodule ℂ V} {H S : Module.End ℂ V}

theorem compress_right (M : Submodule ℂ V) (A : Module.End ℂ V) (x y : M) :
    ⟪x,compress M A y⟫_ℂ = ⟪x.val,A y.val⟫_ℂ := by
  rw [← inner_conj_symm,compress_form,inner_conj_symm]

theorem restrict_symmetric (hs : ∀ x ∈ M, S x ∈ M)
    (he : ∀ x ∈ M, ∀ y ∈ M, ⟪H (S x),y⟫_ℂ = ⟪x,H (S y)⟫_ℂ) :
    (compress M H * S.restrict hs).IsSymmetric := by
  intro x y
  rw [Module.End.mul_apply,Module.End.mul_apply,compress_form,compress_right]
  exact he _ x.property _ y.property

theorem restrict_positive (hs : ∀ x ∈ M, S x ∈ M)
    (he : ∀ x ∈ M, ∀ y ∈ M, ⟪H (S x),y⟫_ℂ = ⟪x,H (S y)⟫_ℂ)
    (hp : ∀ x ∈ M, 0 ≤ (⟪H (S x),x⟫_ℂ).re) :
    (compress M H * S.restrict hs).IsPositive := by
  refine ⟨restrict_symmetric hs he,fun x ↦ ?_⟩
  rw [Module.End.mul_apply,compress_form]
  exact hp _ x.property

theorem compress_zero (h : H.IsPositive) {x : M} (hx : compress M H x = 0) : H x = 0 := by
  apply null h
  rw [← compress_form,hx,inner_zero_left,Complex.zero_re]

end Upq.Hermitian
