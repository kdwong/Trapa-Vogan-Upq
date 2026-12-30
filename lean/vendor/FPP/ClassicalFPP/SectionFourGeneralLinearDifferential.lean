import ClassicalFPP.SectionFourGeneralLinearConnected
import ClassicalFPP.SectionFourGeneralLinearEvaluation
import ClassicalFPP.RationalTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationIrreducibility
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Analytic orbit derivatives of original rational compact representations
are evaluations of actual algebraic tangent derivations. -/

noncomputable section
open Matrix LieAlgebra WithConv
open Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (n : ℕ)

local instance : Algebra (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) ℂ := counitAlgebra ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)

section Curve

variable (γ : ℝ → (Matrix.GeneralLinearGroup (Fin n) ℂ)) (hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ γ) (h0 : γ 0 = 1)

include hs in
private theorem curveCoordinate_differentiable (a : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) :
    DifferentiableAt ℝ (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv a) 0 :=
  ((originalCompactGeneralLinearPoint_contMDiff n a).comp hs).mdifferentiableAt
    (by simp) |>.differentiableAt

private def curveCoordinateDerivative : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₗ[ℂ] ℂ where
  toFun a := deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv a) 0
  map_add' a b := by
    change deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv (a + b)) 0 = _
    simp only [map_add]
    exact deriv_add (curveCoordinate_differentiable n γ hs a)
      (curveCoordinate_differentiable n γ hs b)
  map_smul' c a := by
    change deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv (c • a)) 0 = _
    simp only [map_smul]
    exact deriv_const_smul c (curveCoordinate_differentiable n γ hs a)

/-- Differentiating the original algebraic point evaluations along an
actual smooth curve gives a complex-linear derivation at the identity. -/
def originalCompactCurveDerivation : Derivation ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) ℂ :=
  Derivation.mk' (curveCoordinateDerivative n γ hs) (by
    intro a b
    change deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv (a * b)) 0 =
      Coalgebra.counit (R := ℂ) a * deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv b) 0 +
        Coalgebra.counit (R := ℂ) b * deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv a) 0
    simp only [map_mul]
    have hp := deriv_mul (curveCoordinate_differentiable n γ hs a)
      (curveCoordinate_differentiable n γ hs b)
    change deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv a *
      ((originalCompactGeneralLinearPoint n) (γ t)).ofConv b) 0 =
        deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv a) 0 *
          ((originalCompactGeneralLinearPoint n) (γ 0)).ofConv b +
        ((originalCompactGeneralLinearPoint n) (γ 0)).ofConv a *
          deriv (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv b) 0 at hp
    have he (c : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) : ((originalCompactGeneralLinearPoint n) (γ 0)).ofConv c = Coalgebra.counit (R := ℂ) c := by
      rw [h0, map_one]
      rfl
    rw [he, he] at hp
    exact hp.trans (by ring))

/-- The corresponding left-invariant algebraic tangent uses the original
coordinate Hopf algebra, with no choice of a matrix differential. -/
def originalCompactCurveTangent : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) :=
  identityDerivationEquivLeftInvariant ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) (originalCompactCurveDerivation n γ hs h0)

theorem originalCompactCurveTangent_functional :
    tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) (originalCompactCurveTangent n γ hs h0) =
      (originalCompactCurveDerivation n γ hs h0).toLinearMap := by
  exact congrArg (fun d : Derivation ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) ℂ ↦ d.toLinearMap)
    ((identityDerivationEquivLeftInvariant ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)).symm_apply_apply
      (originalCompactCurveDerivation n γ hs h0))

theorem originalCompactCurveTangent_hasDerivAt (a : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) :
    HasDerivAt (fun t ↦ ((originalCompactGeneralLinearPoint n) (γ t)).ofConv a)
      (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) (originalCompactCurveTangent n γ hs h0) a) 0 := by
  rw [originalCompactCurveTangent_functional]
  exact (curveCoordinate_differentiable n γ hs a).hasDerivAt

/-- Differentiation of a rational coaction is tensor evaluation against
the same algebraic tangent functional on every coefficient. -/
theorem originalCompactCurve_tensor_hasDerivAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (z : W ⊗[ℂ] (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) :
    HasDerivAt (fun t ↦ LinearMap.tensorComponent ((originalCompactGeneralLinearPoint n) (γ t)).ofConv.toLinearMap z)
      (LinearMap.tensorComponent
        (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) (originalCompactCurveTangent n γ hs h0)) z) 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (hasDerivAt_const (0 : ℝ) (0 : W))
  | add z w hz hw => simpa only [map_add, Pi.add_def] using hz.add hw
  | tmul w a =>
    simpa only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply] using
      (originalCompactCurveTangent_hasDerivAt n γ hs h0 a).smul_const w

/-- The actual orbit differential along a smooth curve is the original
coaction evaluated against its algebraic tangent. -/
theorem originalCompactCurve_orbitDerivative
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) V) (v : V) :
    finiteOrbitDerivative inferInstance ((pointRepresentation c).comp (originalCompactGeneralLinearPoint n)) v
      (rootCompactGenerator (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) γ h0) =
        LinearMap.tensorComponent
          (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) (originalCompactCurveTangent n γ hs h0)) (c.coact v) := by
  let e := (Module.finBasis ℂ V).equivFun
  have hρ := isSmoothFiniteRepresentation_of_coordinates 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (originalCompactGeneralLinearPoint n)
    (originalCompactGeneralLinearPoint_contMDiff n) c
  apply e.injective
  have ha := orbit_hasDerivAt_zero inferInstance ((pointRepresentation c).comp (originalCompactGeneralLinearPoint n))
    hρ e γ hs h0 v
  have hb := originalCompactCurve_tensor_hasDerivAt n γ hs h0
    (TensorProduct.map e.toLinearMap (LinearMap.id : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₗ[ℂ] (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)) (c.coact v))
  simp only [LinearMap.tensorComponent_map, LinearMap.comp_id] at hb
  exact ha.unique hb

end Curve

/- The curve argument is now specialized to every tangent of the actual
connected general linear group. -/

def originalCompactAnalyticTangent (X : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) :=
  originalCompactCurveTangent n (fun t ↦ lieGroupExp (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (t • X))
    (contMDiff_lieGroupExp_smul X) (by simp [lieGroupExp_zero])

theorem originalCompactFiniteDifferential_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) V) (X : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix.GeneralLinearGroup (Fin n) ℂ)) (v : V) :
    finiteRepresentationDifferential inferInstance ((pointRepresentation c).comp (originalCompactGeneralLinearPoint n))
      (isSmoothFiniteRepresentation_of_coordinates 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (originalCompactGeneralLinearPoint n)
        (originalCompactGeneralLinearPoint_contMDiff n) c) X v =
      LinearMap.tensorComponent
        (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) (originalCompactAnalyticTangent n X)) (c.coact v) := by
  let γ : ℝ → (Matrix.GeneralLinearGroup (Fin n) ℂ) := fun t ↦ lieGroupExp (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (t • X)
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ γ := contMDiff_lieGroupExp_smul X
  have h0 : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have he : rootCompactGenerator (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) γ h0 = X := mfderiv_lieGroupExp_smul_zero X
  have h := originalCompactCurve_orbitDerivative n γ hs h0 c v
  rw [he] at h
  exact h

end ClassicalFPP.SectionFour
