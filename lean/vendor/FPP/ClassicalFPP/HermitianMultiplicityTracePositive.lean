import ClassicalFPP.HermitianMultiplicityTrace
import ClassicalFPP.CompactOrthogonality
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open scoped ComplexConjugate

namespace ClassicalFPP

variable {V W M : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
  (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hH : H.SeparatingRight)
  (K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (F : M →ₗ[ℂ] (V →ₗ[ℂ] W))
  (hAdj : ∀ m, ∃ A : W →ₗ[ℂ] V, ∀ v w, H v (A w) = K (F m v) w)

/-- The trace of the Hermitian adjoint followed by a nonzero map is positive
when both underlying Hermitian forms are positive. -/
theorem hermitianMultiplicityTraceForm_positive_of_nonzero
    (hsH : H.IsSymm) (hpH : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (hpK : ∀ w, w ≠ 0 → 0 < (K w w).re)
    (m : M) (hm : F m ≠ 0) :
    0 < (hermitianMultiplicityTraceForm H hH K F hAdj m m).re := by
  classical
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore H hsH hpH
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let b := stdOrthonormalBasis ℂ V
  have hne : ∃ i, F m (b i) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hm
    ext v
    rw [← b.sum_repr v]
    simp [h]
  have htrace :
      hermitianMultiplicityTraceForm H hH K F hAdj m m =
        ∑ i, K (F m (b i)) (F m (b i)) := by
    rw [hermitianMultiplicityTraceForm_apply,
      LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, LinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact hermitianMultiplicityAdjoint_spec H hH K F hAdj m (b i) (F m (b i))
  have hnonneg (i) : 0 ≤ (K (F m (b i)) (F m (b i))).re := by
    by_cases hi : F m (b i) = 0
    · simp [hi]
    · exact (hpK _ hi).le
  obtain ⟨i, hi⟩ := hne
  rw [htrace, Complex.re_sum]
  exact Finset.sum_pos' (fun j _ ↦ hnonneg j)
    ⟨i, Finset.mem_univ _, hpK _ hi⟩

end ClassicalFPP
