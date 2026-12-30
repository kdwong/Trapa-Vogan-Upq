import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces
import ClassicalFPP.RetainedLieResults
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private def complexConjugationMap : (ℂ ⊗[ℝ] L) →ₗ⋆[ℂ] (ℂ ⊗[ℝ] L) where
  toFun := complexificationConjugation L
  map_add' := (complexificationConjugation L).map_add
  map_smul' := complexificationConjugation_smul L

/-- The Hermitian extension of a real symmetric bilinear form: conjugate the
first argument of its complex bilinear scalar extension. -/
def complexifiedHermitianForm (B : LinearMap.BilinForm ℝ L) :
    (ℂ ⊗[ℝ] L) →ₗ⋆[ℂ] (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ :=
  LinearMap.comp (B.baseChange ℂ) complexConjugationMap

@[simp] theorem complexifiedHermitianForm_tmul (B : LinearMap.BilinForm ℝ L)
    (a b : ℂ) (x y : L) :
    complexifiedHermitianForm B (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) =
      (B x y : ℂ) * (conj a * b) := by
  change B.baseChange ℂ (conj a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = _
  rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
  rfl

theorem complexifiedHermitianForm_symm (B : LinearMap.BilinForm ℝ L) (hB : B.IsSymm) :
    (complexifiedHermitianForm B).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
    | tmul b y =>
      simp only [complexifiedHermitianForm_tmul, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, hB.eq x y]
      ring

/-- The real part of the diagonal is the sum of the two real diagonal forms. -/
theorem complexifiedHermitianForm_re_parts (B : LinearMap.BilinForm ℝ L) (x : ℂ ⊗[ℝ] L) :
    (complexifiedHermitianForm B x x).re =
      B (complexificationPart Complex.reLm x) (complexificationPart Complex.reLm x) +
        B (complexificationPart Complex.imLm x) (complexificationPart Complex.imLm x) := by
  let a := complexificationPart Complex.reLm x
  let b := complexificationPart Complex.imLm x
  have hx : x = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := complexification_eq_parts x
  conv_lhs => rw [hx]
  simp only [map_add, LinearMap.add_apply, complexifiedHermitianForm_tmul]
  simp [a, b, Complex.mul_re]

/-- Positive real forms have positive Hermitian extensions; no completeness or
topological hypothesis is used. -/
theorem complexifiedHermitianForm_positive (B : LinearMap.BilinForm ℝ L)
    (hB : B.toQuadraticMap.PosDef) (x : ℂ ⊗[ℝ] L) (hx : x ≠ 0) :
    0 < (complexifiedHermitianForm B x x).re := by
  rw [complexifiedHermitianForm_re_parts]
  let a := complexificationPart Complex.reLm x
  let b := complexificationPart Complex.imLm x
  change 0 < B a a + B b b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hx
      have he : x = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := complexification_eq_parts x
      simpa only [ha, hb, TensorProduct.tmul_zero, add_zero] using he
    have hp := hB b hb
    change 0 < B b b at hp
    simpa only [ha, map_zero, LinearMap.zero_apply, zero_add] using hp
  · have hb : 0 ≤ B b b := by
      by_cases hz : b = 0
      · simp [hz]
      · exact le_of_lt (hB b hz)
    exact add_pos_of_pos_of_nonneg (hB a ha) hb

/-- The positive Hermitian extension is separating on the left. -/
theorem complexifiedHermitianForm_separating (B : LinearMap.BilinForm ℝ L)
    (hB : B.toQuadraticMap.PosDef) : (complexifiedHermitianForm B).SeparatingLeft := by
  intro x hx
  by_contra hne
  have hp := complexifiedHermitianForm_positive B hB x hne
  rw [hx x, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

end ClassicalFPP
