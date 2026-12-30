import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith

/-! # Gram realization on the quotient by the radical -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace LinearMap
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {A : Module.End ℂ V}

theorem gram (ha : A.IsPositive) :
    ∃ (n : ℕ) (F : V →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      ∀ x y, ⟪F x,F y⟫_ℂ = ⟪A x,y⟫_ℂ := by
  obtain ⟨n,u,hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    ((isPositive_toContinuousLinearMap_iff A).mpr ha)
  let F : V →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap.comp
      (LinearMap.pi (fun i ↦ innerₛₗ ℂ (u i)))
  refine ⟨n,F,?_⟩
  intro x y
  change _ = ⟪LinearMap.toContinuousLinearMap A x,y⟫_ℂ
  rw [hu,_root_.sum_apply,sum_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪⟪u i,x⟫_ℂ,⟪u i,y⟫_ℂ⟫_ℂ = _
  rw [rankOne_apply,inner_smul_left,RCLike.inner_apply]
  exact mul_comm _ _

theorem null (ha : A.IsPositive) {x : V} (hx : (⟪A x,x⟫_ℂ).re = 0) : A x = 0 := by
  obtain ⟨n,F,hf⟩ := gram ha
  have h : ⟪A x,x⟫_ℂ = 0 := by
    have he : (((⟪A x,x⟫_ℂ).re : ℝ) : ℂ) = ⟪A x,x⟫_ℂ :=
      ha.1.coe_re_inner_apply_self x
    rw [← he,hx,Complex.ofReal_zero]
  have hz := inner_self_eq_zero.mp ((hf x x).trans h)
  apply ext_inner_right ℂ
  intro y
  rw [← hf,hz,inner_zero_left,inner_zero_left]

end Upq.Hermitian
