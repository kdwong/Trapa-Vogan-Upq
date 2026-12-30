import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent
import ClassicalFPP.PointRepresentation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Differentiation of curves of complex algebraic points and their
rational coactions on the original vector spaces. -/

noncomputable section
open WithConv Langlands.LinearAlgebraicGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

private local instance coordinateCurveCounitAlgebra : Algebra B ℂ := counitAlgebra ℂ B

variable (ε : ℝ → B →ₐ[ℂ] ℂ)
  (hd : ∀ b, DifferentiableAt ℝ (fun t ↦ ε t b) 0)
  (h0 : ε 0 = (1 : WithConv (B →ₐ[ℂ] ℂ)).ofConv)

private def coordinateCurveDerivative : B →ₗ[ℂ] ℂ where
  toFun b := deriv (fun t ↦ ε t b) 0
  map_add' a b := by
    change deriv (fun t ↦ ε t (a + b)) 0 = _
    simp only [map_add]
    exact deriv_add (hd a) (hd b)
  map_smul' c b := by
    change deriv (fun t ↦ ε t (c • b)) 0 = _
    simp only [map_smul]
    exact deriv_const_smul c (hd b)

/-- Every differentiable curve of algebraic points through the counit
defines a genuine complex-linear derivation at the identity. -/
def coordinateCurveDerivation : Derivation ℂ B ℂ :=
  Derivation.mk' (coordinateCurveDerivative ε hd) (by
    intro a b
    change deriv (fun t ↦ ε t (a * b)) 0 =
      Coalgebra.counit (R := ℂ) a * deriv (fun t ↦ ε t b) 0 +
        Coalgebra.counit (R := ℂ) b * deriv (fun t ↦ ε t a) 0
    simp only [map_mul]
    have he (b : B) : ε 0 b = Coalgebra.counit (R := ℂ) b := by rw [h0]; rfl
    have h := deriv_mul (hd a) (hd b)
    rw [he, he] at h
    exact h.trans (by ring))

/-- The corresponding left-invariant algebraic tangent. -/
def coordinateCurveTangent : AlgebraicGroupLieAlgebra ℂ B :=
  identityDerivationEquivLeftInvariant ℂ B (coordinateCurveDerivation ε hd h0)

theorem coordinateCurveTangent_functional :
    tangentFunctional B (coordinateCurveTangent ε hd h0) =
      (coordinateCurveDerivation ε hd h0).toLinearMap := by
  exact congrArg (fun d : Derivation ℂ B ℂ ↦ d.toLinearMap)
    ((identityDerivationEquivLeftInvariant ℂ B).symm_apply_apply
      (coordinateCurveDerivation ε hd h0))

theorem coordinateCurveTangent_hasDerivAt (b : B) :
    HasDerivAt (fun t ↦ ε t b)
      (tangentFunctional B (coordinateCurveTangent ε hd h0) b) 0 := by
  rw [coordinateCurveTangent_functional]
  exact (hd b).hasDerivAt

/-- Tensor evaluation differentiates against the same actual tangent. -/
theorem coordinateCurve_tensor_hasDerivAt
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (z : W ⊗[ℂ] B) :
    HasDerivAt (fun t ↦ LinearMap.tensorComponent (ε t).toLinearMap z)
      (LinearMap.tensorComponent (tangentFunctional B (coordinateCurveTangent ε hd h0)) z) 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (hasDerivAt_const (0 : ℝ) (0 : W))
  | add z w hz hw => simpa only [map_add, Pi.add_def] using hz.add hw
  | tmul w b =>
    simpa only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply] using
      (coordinateCurveTangent_hasDerivAt ε hd h0 b).smul_const w

/-- A scalar orbit equation differentiates on the same original vector;
no topological structure on its finite-dimensional carrier is chosen. -/
theorem coordinateCurve_coaction_scalar
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : TauCeti.Comodule ℂ B V) (v : V)
    (f : ℝ → ℂ) (c : ℂ) (hf : HasDerivAt f c 0)
    (hfv : ∀ t, atPoint (ε t) d v = f t • v) :
    LinearMap.tensorComponent (tangentFunctional B (coordinateCurveTangent ε hd h0))
      (d.coact v) = c • v := by
  let e := (Module.finBasis ℂ V).equivFun
  apply e.injective
  have h := coordinateCurve_tensor_hasDerivAt ε hd h0
    (TensorProduct.map e.toLinearMap (LinearMap.id : B →ₗ[ℂ] B) (d.coact v))
  simp only [LinearMap.tensorComponent_map, LinearMap.comp_id] at h
  have he : (fun t ↦ e (LinearMap.tensorComponent (ε t).toLinearMap (d.coact v))) =
      (fun t ↦ f t • e v) := by
    funext t
    change e (atPoint (ε t) d v) = _
    rw [hfv, map_smul]
  change HasDerivAt (fun t ↦ e (LinearMap.tensorComponent (ε t).toLinearMap (d.coact v)))
    (e (LinearMap.tensorComponent (tangentFunctional B (coordinateCurveTangent ε hd h0))
      (d.coact v))) 0 at h
  rw [he] at h
  exact (h.unique (hf.smul_const (e v))).trans (e.map_smul c v).symm

end ClassicalFPP.SectionFour
