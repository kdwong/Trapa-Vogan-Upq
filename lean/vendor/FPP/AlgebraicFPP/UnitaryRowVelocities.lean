import AlgebraicFPP.UnitaryTangentCurves
import AlgebraicFPP.Symplectic.PieriHighest

/-! Matrix derivatives on the original compact row factors. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ContDiff Manifold Matrix.Norms.Operator
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 915000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour UnitarySection
namespace UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "V[" r "]" => Fin r → ℂ
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ

private theorem product_deriv {n m k : ℕ}
    (b : ((V[n]) ⊗[ℂ] (V[m])) →ₗ[ℂ] (V[k]))
    (f : ℝ → (V[n])) (g : ℝ → (V[m])) (x : V[n]) (y : V[m])
    (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0) :
    HasDerivAt (fun t ↦ b (f t ⊗ₜ[ℂ] g t)) (b (x ⊗ₜ[ℂ] g 0) + b (f 0 ⊗ₜ[ℂ] y)) 0 := by
  let L : (V[n]) →ₗ[ℝ] (V[m]) →L[ℝ] (V[k]) :=
    { toFun := fun v ↦ ((TensorProduct.curry b v).restrictScalars ℝ).toContinuousLinearMap
      map_add' := by
        intro u v
        ext w i
        change b ((u+v) ⊗ₜ[ℂ] w) i = (b (u ⊗ₜ[ℂ] w) + b (v ⊗ₜ[ℂ] w)) i
        rw [TensorProduct.add_tmul,map_add]
      map_smul' := by
        intro c u
        ext w i
        change b ((c • u) ⊗ₜ[ℂ] w) i = (c • b (u ⊗ₜ[ℂ] w)) i
        exact congrFun (LinearMap.congr_fun
          (map_smul ((TensorProduct.curry b).restrictScalars ℝ) c u) w) i }
  exact (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf).clm_apply hg

theorem native_matrix_velocity {p k : ℕ}
    (ρ : RationalRepresentation A[p] (V[k])) (X : M[p]) (x : V[k]) :
    HasDerivAt (fun t ↦ act ρ (expCurve X t) x)
      (originalCompactMatrixAction p ρ X x) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  exact nativeCompactCurve_orbit_hasDerivAt p _ (expCurve_smooth X) (expCurve_zero X) X h ρ x

/-- The matrix velocity of a tensor of two native compact orbits. -/
theorem product_velocity {p q l m k : ℕ}
    (ρ : RationalRepresentation A[p] (V[l])) (σ : RationalRepresentation A[q] (V[m]))
    (b : ((V[l]) ⊗[ℂ] (V[m])) →ₗ[ℂ] (V[k]))
    (X : M[p]) (Y : M[q]) (x : V[l]) (y : V[m]) :
    HasDerivAt (fun t ↦ b (act ρ (expCurve X t) x ⊗ₜ[ℂ] act σ (expCurve Y t) y))
      (b (originalCompactMatrixAction p ρ X x ⊗ₜ[ℂ] y +
        x ⊗ₜ[ℂ] originalCompactMatrixAction q σ Y y)) 0 := by
  have h := product_deriv b _ _ _ _ (native_matrix_velocity ρ X x) (native_matrix_velocity σ Y y)
  rw [map_add]
  simpa only [expCurve_zero,act_one] using h

end UnitaryPieri

end ClassicalFPP
