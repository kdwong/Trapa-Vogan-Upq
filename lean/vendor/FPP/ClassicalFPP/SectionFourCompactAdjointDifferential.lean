import ClassicalFPP.SectionFourCompactOriginalAdjoint
import ClassicalFPP.SectionFourHomDifferential
import ClassicalFPP.SectionFourSymplecticDefiningDifferential
import ClassicalFPP.RationalLieAction

/-! The canonical compact tangent homomorphism and the differential of
its original rational adjoint coaction. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option maxHeartbeats 900000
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

def compactDefiningMatrixLieHom : AlgebraicGroupLieAlgebra ℂ A →ₗ⁅ℂ⁆ N :=
  letI := compactSymplecticDefiningRepresentation r
  (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] N).toLieEquiv.toLieHom.comp
    (lieAction V)

theorem compactDefiningMatrixLieHom_apply (Z : AlgebraicGroupLieAlgebra ℂ A) :
    compactDefiningMatrixLieHom r Z =
      rationalDefiningDifferentialMatrix (compactSymplecticDefiningRepresentation r) Z :=
  (rationalDefiningDifferentialMatrix_eq _ _).symm

theorem compactDefiningMatrixLieHom_mem (Z : AlgebraicGroupLieAlgebra ℂ A) :
    compactDefiningMatrixLieHom r Z ∈ spC := by
  rw [compactDefiningMatrixLieHom_apply]
  let E := compactSymplecticDefiningRepresentation r
  have hJ : (rationalDefiningCoefficientMatrix E).transpose * Matrix.J (Fin r) A *
      rationalDefiningCoefficientMatrix E = Matrix.J (Fin r) A := by
    rw [compactSymplecticDefiningRepresentation_coefficients]
    exact compactComplexDefiningMatrix_symplectic r
  have h := rationalDefiningDifferentialMatrix_symplectic E hJ Z
  change rationalDefiningDifferentialMatrix E Z ∈
    skewAdjointMatricesLieSubalgebra (Matrix.J (Fin r) ℂ)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (rationalDefiningDifferentialMatrix E Z).transpose * Matrix.J (Fin r) ℂ =
    Matrix.J (Fin r) ℂ * (-rationalDefiningDifferentialMatrix E Z)
  rw [Matrix.mul_neg]
  exact eq_neg_of_add_eq_zero_left h

def compactDefiningSymplecticLieHom : AlgebraicGroupLieAlgebra ℂ A →ₗ⁅ℂ⁆ spC where
  toFun Z := ⟨compactDefiningMatrixLieHom r Z, compactDefiningMatrixLieHom_mem r Z⟩
  map_add' Z W := Subtype.ext (map_add (compactDefiningMatrixLieHom r) Z W)
  map_smul' z Z := Subtype.ext (map_smul (compactDefiningMatrixLieHom r) z Z)
  map_lie' {Z W} := Subtype.ext (LieHom.map_lie (compactDefiningMatrixLieHom r) Z W)

theorem compactDefiningSymplecticLieHom_fixed (Z : AlgebraicGroupLieAlgebra ℂ A) :
    -(compactDefiningSymplecticLieHom r Z).val.transpose =
      (compactDefiningSymplecticLieHom r Z).val := by
  change -(compactDefiningMatrixLieHom r Z).transpose = compactDefiningMatrixLieHom r Z
  rw [compactDefiningMatrixLieHom_apply]
  apply rationalDefiningDifferentialMatrix_compact
  rw [compactSymplecticDefiningRepresentation_coefficients]
  exact compactComplexDefiningMatrix_orthogonal r

def compactOriginalTangentInclusion :
    AlgebraicGroupLieAlgebra ℂ A →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] spR :=
  (symplecticComplexification (I := Fin r)).symm.toLieHom.comp
    (compactDefiningSymplecticLieHom r)

theorem compactMatrixAdjoint_differential (Z : AlgebraicGroupLieAlgebra ℂ A) (X : N) :
    letI := compactMatrixAdjoint r
    coactComponent (tangentFunctional A Z) X =
      compactDefiningMatrixLieHom r Z * X - X * compactDefiningMatrixLieHom r Z := by
  let E := compactSymplecticDefiningRepresentation r
  let c := homComodule E E (compactCoordinateAlgebraicPointsSeparate r)
  let e : Module.End ℂ V ≃ₐ[ℂ] N := LinearMap.toMatrixAlgEquiv'
  letI := E
  letI := c
  letI := compactMatrixAdjoint r
  have hn := differential_natural Z (transportHom c e.symm.toLinearEquiv) X
  change coactComponent (tangentFunctional A Z) (e.symm X) =
    e.symm (coactComponent (tangentFunctional A Z) X) at hn
  have hH : e.symm (compactDefiningMatrixLieHom r Z) =
      (coactComponent (tangentFunctional A Z) : Module.End ℂ V) := by
    change e.symm (e (coactComponent (tangentFunctional A Z))) = _
    exact e.symm_apply_apply _
  apply e.symm.injective
  rw [← hn, map_sub, map_mul, map_mul, hH]
  apply LinearMap.ext
  intro v
  exact rationalEndomorphism_differential E (compactCoordinateAlgebraicPointsSeparate r)
    Z (e.symm X) v

theorem compactSymplecticAdjoint_differential (Z : AlgebraicGroupLieAlgebra ℂ A) (X : spC) :
    letI := compactSymplecticAdjoint r
    coactComponent (tangentFunctional A Z) X = ⁅compactDefiningSymplecticLieHom r Z, X⁆ := by
  letI := compactSymplecticAdjoint r
  letI := compactMatrixAdjoint r
  have hn := differential_natural Z (compactSymplecticAdjointInclusion r) X
  change coactComponent (tangentFunctional A Z)
      ((compactSymplecticAdjointInclusion r).toLinearMap X) =
    (compactSymplecticAdjointInclusion r).toLinearMap
      (coactComponent (tangentFunctional A Z) X) at hn
  rw [compactSymplecticAdjointInclusion_linear] at hn
  change coactComponent (tangentFunctional A Z) X.val =
    (coactComponent (tangentFunctional A Z) X).val at hn
  apply Subtype.ext
  change (coactComponent (tangentFunctional A Z) X).val =
    compactDefiningMatrixLieHom r Z * X.val - X.val * compactDefiningMatrixLieHom r Z
  rw [← hn, compactMatrixAdjoint_differential]

theorem compactOriginalAdjoint_differential (Z : AlgebraicGroupLieAlgebra ℂ A)
    (X : ℂ ⊗[ℝ] spR) :
    letI := compactOriginalAdjoint r
    coactComponent (tangentFunctional A Z) X = ⁅compactOriginalTangentInclusion r Z, X⁆ := by
  let e := symplecticComplexification (I := Fin r)
  letI := compactSymplecticAdjoint r
  letI := compactOriginalAdjoint r
  have hn := differential_natural Z (transportHom (compactSymplecticAdjoint r) e.toLinearEquiv) X
  change coactComponent (tangentFunctional A Z) (e X) =
    e (coactComponent (tangentFunctional A Z) X) at hn
  apply e.injective
  change e (coactComponent (tangentFunctional A Z) X) =
    e ⁅compactOriginalTangentInclusion r Z, X⁆
  rw [← hn, LieEquiv.map_lie, compactSymplecticAdjoint_differential]
  change ⁅compactDefiningSymplecticLieHom r Z, e X⁆ =
    ⁅e (e.symm (compactDefiningSymplecticLieHom r Z)), e X⁆
  rw [e.apply_symm_apply]

end ClassicalFPP.SectionFour
