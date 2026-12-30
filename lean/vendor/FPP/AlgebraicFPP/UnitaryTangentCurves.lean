import ClassicalFPP.SectionFourUnitaryHighestDifferential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Tangent curves for both general linear factors of a unitary compact group. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection

open scoped ContDiff Manifold Matrix.Norms.Operator

variable {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)

/-- The real one-parameter subgroup with derivative the prescribed
complex matrix at the identity. -/
def expCurve (t : ℝ) : GeneralLinearGroup (Fin n) ℂ :=
  (NormedSpace.isUnit_exp (t • X)).unit

theorem expCurve_zero : expCurve X 0 = 1 := by
  apply Units.ext
  simp [expCurve]

theorem expCurve_smooth :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ (expCurve X) := by
  apply ContMDiff.of_comp_isOpenEmbedding (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ))
    (f := expCurve X) (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℂ))
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
    (fun t : ℝ ↦ NormedSpace.exp (t • X))
  rw [contMDiff_iff_contDiff]
  have he : ContDiff ℝ ∞
      (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
    contDiff_iff_contDiffAt.mpr fun a ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) a).contDiffAt
  exact he.comp (contDiff_id.smul contDiff_const)

theorem expCurve_entry_derivative (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (expCurve X t).val i j) (X i j) 0 := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

end UnitarySection

end ClassicalFPP
