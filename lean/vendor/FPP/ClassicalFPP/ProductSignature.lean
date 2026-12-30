import ClassicalFPP.FirstLevel
import ClassicalFPP.TensorHermitianFactorization

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Tensoring both witnesses with the same nonisotropic vector preserves opposite signs.
The subspace hypothesis is the first-level inclusion required in Corollary 10.2. -/
theorem indefiniteOn_of_tensor_diagonal
    (a : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (q : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ) (hq : q.IsSymm)
    (hb : ∀ v w, b (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) = a v v * q w w)
    {S : Submodule ℂ V} {T : Submodule ℂ (V ⊗[ℂ] W)}
    (ha : IndefiniteOn a S) (w₀ : W) (hw₀ : q w₀ w₀ ≠ 0)
    (hST : ∀ v ∈ S, v ⊗ₜ[ℂ] w₀ ∈ T) : IndefiniteOn b T := by
  have him : (q w₀ w₀).im = 0 := Complex.conj_eq_iff_im.mp (hq.eq w₀ w₀)
  have hre : (q w₀ w₀).re ≠ 0 := fun hz => hw₀ (Complex.ext hz him)
  have hd (v : V) : (b (v ⊗ₜ[ℂ] w₀) (v ⊗ₜ[ℂ] w₀)).re =
      (a v v).re * (q w₀ w₀).re := by
    rw [hb, Complex.mul_re, him, mul_zero, sub_zero]
  obtain ⟨v, hv, u, hu, hp, hn⟩ := ha
  rcases lt_or_gt_of_ne hre with hr | hr
  · refine ⟨u ⊗ₜ[ℂ] w₀, hST u hu, v ⊗ₜ[ℂ] w₀, hST v hv, ?_, ?_⟩
    · rw [hd]
      exact mul_pos_of_neg_of_neg hn hr
    · rw [hd]
      exact mul_neg_of_pos_of_neg hp hr
  · refine ⟨v ⊗ₜ[ℂ] w₀, hST v hv, u ⊗ₜ[ℂ] w₀, hST u hu, ?_, ?_⟩
    · rw [hd]
      exact mul_pos hp hr
    · rw [hd]
      exact mul_neg_of_neg_of_pos hn hr

/-- A nonzero subspace with nondegenerate restricted form contains a
nonisotropic vector. -/
theorem exists_nonisotropic_in_submodule (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (S : Submodule ℂ V) (hS : S ≠ ⊥)
    (h : (b.domRestrict₁₂ S S).Nondegenerate) : ∃ v ∈ S, b v v ≠ 0 := by
  by_contra! hn
  have hz : b.domRestrict₁₂ S S = 0 :=
    sesquilinear_eq_zero_of_diagonal _ (fun v => hn v.val v.property)
  obtain ⟨v, hv, hv₀⟩ := S.ne_bot_iff.mp hS
  have he : (⟨v, hv⟩ : S) = 0 := h.1 _ (fun w => by rw [hz]; rfl)
  exact hv₀ (congrArg Subtype.val he)

/-- The corresponding sign transfer from the second tensor factor. -/
theorem indefiniteOn_of_tensor_diagonal_right
    (a : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (q : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ) (ha : a.IsSymm)
    (hb : ∀ v w, b (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) = a v v * q w w)
    {S : Submodule ℂ W} {T : Submodule ℂ (V ⊗[ℂ] W)}
    (hq : IndefiniteOn q S) (v₀ : V) (hv₀ : a v₀ v₀ ≠ 0)
    (hST : ∀ w ∈ S, v₀ ⊗ₜ[ℂ] w ∈ T) : IndefiniteOn b T := by
  let e := TensorProduct.comm ℂ W V
  let b' := (b.compl₂ e.toLinearMap).comp e.toLinearMap
  have hd (w : W) (v : V) : b' (w ⊗ₜ[ℂ] v) (w ⊗ₜ[ℂ] v) = q w w * a v v := by
    change b (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) = _
    rw [hb, mul_comm]
  have ht : IndefiniteOn b' (T.comap e.toLinearMap) :=
    indefiniteOn_of_tensor_diagonal q a b' ha hd hq v₀ hv₀
      (fun w hw => by simpa [e] using hST w hw)
  obtain ⟨u, hu, v, hv, hp, hn⟩ := ht
  exact ⟨e u, hu, e v, hv, hp, hn⟩

end ClassicalFPP
