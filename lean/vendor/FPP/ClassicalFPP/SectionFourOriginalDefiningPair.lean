import AlgebraicFPP.Symplectic.SplitPair
import ClassicalFPP.SectionFourOriginalCartanPair
import ClassicalFPP.SectionFourHomDifferential
import ClassicalFPP.PairCategory

noncomputable section
open Matrix LieAlgebra CategoryTheory ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r
local notation "V" => Idx → ℂ
local notation "N" => Matrix Idx Idx ℂ
local notation "spC" => LieAlgebra.Symplectic.sp (Fin r) ℂ
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR

local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp

def originalSymplecticDefiningAction : g →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (Matrix.toLinAlgEquiv' : N ≃ₐ[ℂ] Module.End ℂ V).toLieEquiv.toLieHom.comp
    ((spC).incl.comp (symplecticComplexification (I := Fin r)).toLieHom)

def originalSymplecticDefiningActionHom :
    letI := compactOriginalAdjoint r
    letI := homComodule (compactSymplecticDefiningRepresentation r)
      (compactSymplecticDefiningRepresentation r) (compactCoordinateAlgebraicPointsSeparate r)
    Hom ℂ A g (Module.End ℂ V) := by
  let E := compactSymplecticDefiningRepresentation r
  let c := homComodule E E (compactCoordinateAlgebraicPointsSeparate r)
  let e : Module.End ℂ V ≃ₐ[ℂ] N := LinearMap.toMatrixAlgEquiv'
  letI := compactSymplecticAdjoint r
  letI := compactOriginalAdjoint r
  letI := compactMatrixAdjoint r
  letI := c
  exact (transportHom c e.symm.toLinearEquiv).comp
    ((compactSymplecticAdjointInclusion r).comp
      (transportHom (compactSymplecticAdjoint r) (symplecticComplexification (I := Fin r)).toLinearEquiv))

theorem originalSymplecticDefiningActionHom_linear :
    letI := compactOriginalAdjoint r
    letI := homComodule (compactSymplecticDefiningRepresentation r)
      (compactSymplecticDefiningRepresentation r) (compactCoordinateAlgebraicPointsSeparate r)
    (originalSymplecticDefiningActionHom r).toLinearMap = (originalSymplecticDefiningAction r).toLinearMap := by
  letI := compactSymplecticAdjoint r
  letI := compactMatrixAdjoint r
  change (Matrix.toLinAlgEquiv'.toLinearMap.comp
    ((compactSymplecticAdjointInclusion r).toLinearMap.comp
      (symplecticComplexification (I := Fin r)).toLinearMap)) = _
  rw [compactSymplecticAdjointInclusion_linear]
  rfl

theorem originalSymplecticDefiningAction_differential (D : AlgebraicGroupLieAlgebra ℂ A) :
    letI := compactSymplecticDefiningRepresentation r
    originalSymplecticDefiningAction r ((originalSymplecticCartanPair r).inclusion D) =
      coactComponent (tangentFunctional A D) := by
  letI := compactSymplecticDefiningRepresentation r
  let e := symplecticComplexification (I := Fin r)
  change Matrix.toLinAlgEquiv' (e (e.symm (compactDefiningSymplecticLieHom r D))).val = _
  rw [e.apply_symm_apply]
  change Matrix.toLinAlgEquiv'
    (LinearMap.toMatrixAlgEquiv' (coactComponent (tangentFunctional A D))) = _
  exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _

/-- The original finite-dimensional symplectic defining representation,
with its actual Lie action, original compact coaction and full pair compatibility. -/
def originalSymplecticDefiningGKModule : Representations (originalSymplecticCartanPair r).pairCoordinates :=
  Representations.ofCoefficients (ModuleCat.of ℂ V) (originalSymplecticDefiningAction r) (compactSymplecticDefiningRepresentation r) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · exact originalSymplecticDefiningAction_differential r
    · let E := compactSymplecticDefiningRepresentation r
      let c := homComodule E E (compactCoordinateAlgebraicPointsSeparate r)
      letI := E
      letI := compactOriginalAdjoint r
      letI := c
      letI := tensor ℂ A (Module.End ℂ V) V
      letI := tensor ℂ A g V
      let F := (rationalEndomorphismEvaluation E (compactCoordinateAlgebraicPointsSeparate r)).comp
        (Hom.tensorMap (originalSymplecticDefiningActionHom r) (Hom.id ℂ A V))
      refine ⟨F, ?_⟩
      apply TensorProduct.ext'
      intro X v
      change (originalSymplecticDefiningActionHom r).toLinearMap X v =
        originalSymplecticDefiningAction r X v
      rw [originalSymplecticDefiningActionHom_linear]
      rfl

instance originalSymplecticDefiningGKModule_finite :
    FiniteDimensional ℂ (originalSymplecticDefiningGKModule r).V :=
  inferInstanceAs (FiniteDimensional ℂ V)

theorem originalSymplecticDefiningGKModule_action (X : g) :
    LinearMap.toMatrixAlgEquiv' ((originalSymplecticDefiningGKModule r).action X) =
      (symplecticComplexification X).val :=
  LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

theorem originalSymplecticDefiningGKModule_compact (f : A →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint f (originalSymplecticDefiningGKModule r).coaction) =
      (compactComplexDefiningMatrix r).map f := by
  have hc : (originalSymplecticDefiningGKModule r).coaction =
      compactSymplecticDefiningRepresentation r := by
    unfold originalSymplecticDefiningGKModule
    exact Representations.coaction_ofCoefficients _ _ _ _
  rw [hc]
  have h := rationalDefiningPointMatrix_eq (compactSymplecticDefiningRepresentation r) (WithConv.toConv f)
  rw [compactSymplecticDefiningRepresentation_coefficients] at h
  exact h

end ClassicalFPP.SectionFour
