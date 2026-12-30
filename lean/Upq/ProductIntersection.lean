import Upq.InverseForm

/-! # Lemma 6.3, equation (35) -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {U R W J K : Module.End ℂ V} {M : Submodule ℂ V}

theorem positive_cancel {A B : V ≃ₗ[ℂ] V} (ha : A.toLinearMap.IsPositive)
    (hb : B.toLinearMap.IsPositive) (hj : J.IsSymmetric) (hk : K.IsSymmetric)
    (he : J = A.toLinearMap * K * B.toLinearMap) : J.IsPositive ↔ K.IsPositive := by
  have hi : K = A.symm.toLinearMap * J * B.symm.toLinearMap := by
    ext x
    simp [he]
  constructor
  · intro hp
    rw [hi] at hk ⊢
    exact triple ha.toLinearMap_symm hp hb.toLinearMap_symm hk
  · intro hp
    rw [he] at hj ⊢
    exact triple ha hp hb hj

theorem compare_forms (hu : U.IsPositive) (hw : W.IsPositive) (hr : R.IsSymmetric)
    (hj : J.IsSymmetric) (hj' : J = U*R*W) (hm : J.range ≤ M)
    (hm₁ : M ≤ U.range) (hm₂ : M ≤ W.range) :
    (compress M R).IsPositive ↔ (compress M J).IsPositive := by
  obtain ⟨f,A,hf,ha,hfa⟩ := inverse_form hu hm₁
  obtain ⟨g,B,hg,hb,hgb⟩ := inverse_form hw hm₂
  apply positive_cancel ha hb (compress_symm M hr) (compress_symm M hj)
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change _ = ⟪A.toLinearMap (compress M J (B x)),y⟫_ℂ
  rw [compress_form,ha.1]
  change _ = ⟪compress M J (B x),A y⟫_ℂ
  rw [compress_form,hgb,hfa]
  change _ = ⟪J (M.subtype (adjoint M.subtype (g x))),M.subtype (adjoint M.subtype (f y))⟫_ℂ
  rw [projected hj hm,projection_inner (hm (mem_range_self J (g x)))]
  rw [hj',Module.End.mul_apply,Module.End.mul_apply,hg,hu.1,hf]

omit [FiniteDimensional ℂ V] in
theorem range_intersection (hu : U.IsSymmetric) (hw : W.IsSymmetric)
    (hr : R.IsSymmetric) (hj : (U*R*W).IsSymmetric) :
    (U*R*W).range ≤ U.range ⊓ W.range := by
  rintro _ ⟨x,rfl⟩
  refine ⟨⟨R (W x),rfl⟩,⟨R (U x),?_⟩⟩
  apply ext_inner_right ℂ
  intro y
  rw [hj,hw,hr,hu]
  rfl

/-- Equation (35). No factor is required to be invertible. -/
theorem intersection (hu : U.IsPositive) (hw : W.IsPositive)
    (hr : R.IsSymmetric) (hj : (U*R*W).IsSymmetric) :
    (U*R*W).IsPositive ↔ ∀ x ∈ U.range ⊓ W.range, 0 ≤ (⟪R x,x⟫_ℂ).re := by
  have hm := range_intersection hu.1 hw.1 hr hj
  rw [← positive_compress hj hm,← compare_forms hu hw hr hj rfl hm inf_le_left inf_le_right]
  exact compress_nonnegative _ hr

end Upq.Hermitian
