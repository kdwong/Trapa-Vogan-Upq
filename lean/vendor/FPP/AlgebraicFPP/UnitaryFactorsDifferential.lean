import AlgebraicFPP.UnitaryRowVelocities
import AlgebraicFPP.Symplectic.PieriProductFactors

/-! Differentiation of the two compact factors for arbitrary unitary coordinates. -/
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
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] {p q : ℕ}
  {C : UnitaryCompactCoordinates A p q} {τ : CompactType A}
local notation "B" => ℂ ⊗[ℝ] A
local notation "K" => AlgebraicGroupLieAlgebra ℂ (B)

abbrev topVelocity (C : UnitaryCompactCoordinates A p q) (D : K) : M[p] :=
  fun i j ↦ tangentFunctional (B) D (C.topEntry i j)

abbrev bottomVelocity (C : UnitaryCompactCoordinates A p q) (D : K) : M[q] :=
  fun i j ↦ tangentFunctional (B) D (C.bottomEntry i j)

/-- Every compact tangent is realized by the two simultaneous matrix
exponentials. The derivative is evaluated in the given rational type. -/
theorem orbit_velocity (C : UnitaryCompactCoordinates A p q) (D : K)
    (τ : CompactType A) (v : V[τ.dim]) :
    letI := τ.action
    HasDerivAt (fun t ↦ atPoint (C.points.symm
        (expCurve (topVelocity C D) t,expCurve (bottomVelocity C D) t)).ofConv τ.action v)
      (RationalComodule.lieAction («B» := (B)) (V[τ.dim]) D v) (0 : ℝ) := by
  letI := τ.action
  let X := topVelocity C D
  let Y := bottomVelocity C D
  let ε : ℝ → (B) →ₐ[ℂ] ℂ := fun t ↦ unitaryCompactMatrixPoint C (expCurve X t,expCurve Y t)
  have hd : ∀ z, DifferentiableAt ℝ (fun t ↦ ε t z) 0 :=
    unitaryCompactMatrixPoint_curve_differentiable C _ _ (expCurve_smooth X) (expCurve_smooth Y)
  have h0 : ε 0 = (1 : WithConv ((B) →ₐ[ℂ] ℂ)).ofConv := by
    dsimp only [ε]
    rw [expCurve_zero,expCurve_zero,unitaryCompactMatrixPoint_one]
  have hD : coordinateCurveTangent ε hd h0 = D := by
    apply unitaryCompact_tangent_ext C
    · intro i j
      have he := coordinateCurveTangent_hasDerivAt ε hd h0 (C.topEntry i j)
      simp only [ε,unitaryCompactMatrixPoint_top] at he
      exact he.unique (expCurve_entry_derivative X i j)
    intro i j
    have he := coordinateCurveTangent_hasDerivAt ε hd h0 (C.bottomEntry i j)
    simp only [ε,unitaryCompactMatrixPoint_bottom] at he
    exact he.unique (expCurve_entry_derivative Y i j)
  have h := coordinateCurve_tensor_hasDerivAt ε hd h0 (τ.action.coact v)
  rw [hD] at h
  have he (t : ℝ) : C.points.symm (expCurve X t,expCurve Y t) = toConv (ε t) := by
    apply C.points.injective
    exact (C.points.apply_symm_apply _).trans (unitaryCompactMatrixPoint_points C _).symm
  change HasDerivAt (fun t ↦ atPoint (C.points.symm (expCurve X t,expCurve Y t)).ofConv
    τ.action v) _ _
  simp only [he]
  exact h

/-- The action of a compact tangent on the tensor factors of a simple
type is the sum of the actions of the two diagonal blocks. -/
theorem Factors.differential (S : Factors C τ) (D : K)
    (x : V[S.left.dim]) (y : V[S.right.dim]) :
    letI := τ.action
    RationalComodule.lieAction («B» := (B)) (V[τ.dim]) D (S.equiv (x ⊗ₜ[ℂ] y)) =
      S.equiv (originalCompactMatrixAction p S.left.action (topVelocity C D) x ⊗ₜ[ℂ] y +
        x ⊗ₜ[ℂ] originalCompactMatrixAction q S.right.action (bottomVelocity C D) y) := by
  letI := τ.action
  have h := orbit_velocity C D τ (S.equiv (x ⊗ₜ[ℂ] y))
  simp only [S.action] at h
  exact h.unique (product_velocity S.left.action S.right.action S.equiv.toLinearMap
    (topVelocity C D) (bottomVelocity C D) x y)

end UnitaryPieri

end ClassicalFPP
