import ClassicalFPP.SectionSixUnitaryDefiningComodule
import ClassicalFPP.SectionFourPairDeterminantCharacter

/-! The defining module and determinant character of the given unitary pair. -/

noncomputable section
open Matrix Module WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  (C : UnitaryMatrixCoordinates F)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "M" => UnitaryMatrixLie p q
local notation "V" => Fin (p + q) → ℂ

local instance : Group (WithConv (A →ₐ[ℂ] ℂ)) := AlgHom.convGroup

private theorem unitaryCoordinatePoint_apply (k : A →ₐ[ℂ] ℂ) (v : V) :
    atPoint k (unitaryCoordinateDefiningRepresentation C) v =
      (unitaryCoordinatePointMatrix C (toConv k)) *ᵥ v := by
  rw [← Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'
    (atPoint k (unitaryCoordinateDefiningRepresentation C)),
    unitaryCoordinateDefiningRepresentation_point]
  rfl

def unitaryCoordinateDefiningGKModule : Representations.{0} P :=
  Representations.ofCoefficients (ModuleCat.of ℂ V) ((Matrix.toLinAlgEquiv' : M ≃ₐ[ℂ] Module.End ℂ V).toLieEquiv.toLieHom.comp C.lie.toLieHom) (unitaryCoordinateDefiningRepresentation C) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro Z
      apply (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] M).injective
      rw [unitaryCoordinateDefiningRepresentation_tangent]
      exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _
    · let E := unitaryCoordinateDefiningRepresentation C
      letI := E
      letI := P.adjoint
      letI := tensor ℂ A g V
      let action := (Matrix.toLinAlgEquiv' : M ≃ₐ[ℂ] Module.End ℂ V).toLieEquiv.toLieHom.comp C.lie.toLieHom
      let L := TensorProduct.lift action.toLinearMap
      refine ⟨⟨L, ?_⟩, rfl⟩
      apply colinear_of_algebraicPoints (unitaryCoordinate_pointsSeparate C)
      intro k z
      have hz : L.comp (atPoint k (tensor ℂ A g V)) = (atPoint k E).comp L := by
        apply TensorProduct.ext'
        intro x v
        simp only [LinearMap.comp_apply, atPoint_tensor, L, TensorProduct.lift.tmul]
        change Matrix.toLinAlgEquiv' (C.lie (atPoint k P.adjoint x)) (atPoint k E v) =
          atPoint k E (Matrix.toLinAlgEquiv' (C.lie x) v)
        have hAd : C.lie (atPoint k P.adjoint x) =
            unitaryCoordinatePointMatrix C (toConv k) * C.lie x *
              unitaryCoordinatePointMatrix C ((toConv k)⁻¹) := by
          change C.lie (atPoint k P.adjoint x) =
            C.compactCoordinateMatrix.map k * C.lie x *
              C.compactCoordinateMatrix.map ((toConv k)⁻¹).ofConv
          simp only [unitaryCompactCoordinateMatrix_eval, toConv_ofConv,
            map_inv, Prod.fst_inv, Prod.snd_inv, Matrix.GeneralLinearGroup.coe_inv]
          exact C.adjoint (toConv k) x
        have hK : unitaryCoordinatePointMatrix C ((toConv k)⁻¹) *
            unitaryCoordinatePointMatrix C (toConv k) = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        rw [hAd, Matrix.toLinAlgEquiv'_apply, unitaryCoordinatePoint_apply,
          unitaryCoordinatePoint_apply, Matrix.toLinAlgEquiv'_apply]
        simp only [Matrix.mulVec_mulVec, mul_assoc, hK, mul_one]
      exact LinearMap.congr_fun hz z

@[simp] theorem unitaryCoordinateDefiningGKModule_coaction :
    (unitaryCoordinateDefiningGKModule C).coaction = unitaryCoordinateDefiningRepresentation C := by
  unfold unitaryCoordinateDefiningGKModule
  rw [Representations.coaction_ofCoefficients]

instance unitaryCoordinateDefiningGKModule_finite :
    FiniteDimensional ℂ (unitaryCoordinateDefiningGKModule C).V :=
  inferInstanceAs (FiniteDimensional ℂ V)

theorem unitaryCoordinateDefiningGKModule_action (x : g) :
    LinearMap.toMatrixAlgEquiv' ((unitaryCoordinateDefiningGKModule C).action x) = C.lie x :=
  LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

def unitaryCoordinateDeterminantCharacter (n : ℕ) : PairCharacter P :=
  pairDeterminantCharacter (unitaryCoordinateDefiningGKModule C) n

theorem unitaryCoordinateDeterminantCharacter_differential (n : ℕ) (x : g) :
    (unitaryCoordinateDeterminantCharacter C n).differential x =
      (n : ℂ) * (C.lie x).trace := by
  change (n : ℂ) * LinearMap.trace ℂ V ((unitaryCoordinateDefiningGKModule C).action x) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (p + q)))]
  change (n : ℂ) * (LinearMap.toMatrixAlgEquiv'
    ((unitaryCoordinateDefiningGKModule C).action x)).trace = _
  rw [unitaryCoordinateDefiningGKModule_action]

theorem unitaryCoordinateDeterminantCharacter_point (n : ℕ) (k : A →ₐ[ℂ] ℂ) :
    k ((unitaryCoordinateDeterminantCharacter C n).value : A) =
      (C.compactCoordinateMatrix.map k).det ^ n := by
  let E := unitaryCoordinateDefiningGKModule C
  have hc : k (pairDeterminantCoefficient E) = (atPoint k E.coaction).det := by
    letI := E.coaction
    exact (det_atPoint k E.coaction).symm
  change k (pairDeterminantCoefficient E ^ n) = _
  have hd : (atPoint k E.coaction).det = (C.compactCoordinateMatrix.map k).det := by
    let b : Basis (Fin (p + q)) ℂ E.V := Pi.basisFun ℂ (Fin (p + q))
    rw [← LinearMap.det_toMatrix b]
    change (LinearMap.toMatrixAlgEquiv' (atPoint k E.coaction)).det = _
    rw [show E.coaction = unitaryCoordinateDefiningRepresentation C from
      unitaryCoordinateDefiningGKModule_coaction C,unitaryCoordinateDefiningRepresentation_point]
  rw [map_pow, hc, hd]

end ClassicalFPP.SectionSix
