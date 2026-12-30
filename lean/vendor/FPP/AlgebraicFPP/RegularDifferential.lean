import AlgebraicFPP.CompactPair
import ClassicalFPP.TangentHopfQuotient

/-! Differentials of real regular functions separate complexified tangent vectors. -/
noncomputable section

open LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate
namespace ClassicalFPP.ClassicalLinearRealGroup
set_option autoImplicit false
set_option maxHeartbeats 560000

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ A
local notation "𝔤" => ℂ ⊗[ℝ] 𝔤₀

theorem differential_tmul (a : A) (z : ℂ) (X : 𝔤₀) :
    differential a (z ⊗ₜ[ℝ] X) = z * (Coalgebra.counit (R := ℝ) (X.val a) : ℂ) := by
  simp [differential, Algebra.smul_def, mul_comm]

theorem differential_conjugate (a : A) (X : 𝔤) :
    differential a (complexificationConjugation 𝔤₀ X) = conj (differential a X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul z x => simp [differential_tmul]
  | add _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]

private theorem real_parts (X : 𝔤) :
    ∃ x y : 𝔤₀, X = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
  induction X using TensorProduct.induction_on with
  | zero => exact ⟨0,0,by simp⟩
  | tmul z a =>
    refine ⟨z.re • a,z.im • a,?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simp [Algebra.smul_def]
  | add _ _ h k =>
    obtain ⟨x,y,rfl⟩ := h
    obtain ⟨x',y',rfl⟩ := k
    exact ⟨x+x',y+y',by
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm]⟩

private theorem tangent_zero (X : 𝔤₀) (h : ∀ a, Coalgebra.counit (R := ℝ) (X.val a) = 0) :
    X = 0 := by
  letI := counitAlgebra ℝ A
  apply (identityDerivationEquivLeftInvariant ℝ A).symm.injective
  rw [map_zero]
  apply Derivation.ext
  exact h

/-- A complex tangent vector is determined by its values on real regular functions. -/
theorem differential_ext {X Y : 𝔤} (h : ∀ a : A, differential a X = differential a Y) :
    X = Y := by
  obtain ⟨x,y,e⟩ := real_parts (X - Y)
  have he (a : A) :
      (Coalgebra.counit (R := ℝ) (x.val a) : ℂ) +
      Complex.I * (Coalgebra.counit (R := ℝ) (y.val a) : ℂ) = 0 := by
    have ha : differential a (X-Y) = 0 := by rw [map_sub,h,sub_self]
    simpa only [e,map_add,differential_tmul,one_mul] using ha
  have hx := tangent_zero x fun a ↦ by simpa [Complex.mul_re] using congrArg Complex.re (he a)
  have hy := tangent_zero y fun a ↦ by simpa [Complex.mul_im] using congrArg Complex.im (he a)
  apply sub_eq_zero.mp
  simpa only [hx,hy,TensorProduct.tmul_zero,add_zero] using e

end ClassicalFPP.ClassicalLinearRealGroup
