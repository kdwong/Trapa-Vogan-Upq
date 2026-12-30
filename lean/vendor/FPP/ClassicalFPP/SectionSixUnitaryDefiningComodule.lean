import ClassicalFPP.SectionFourUnitaryCartanCoordinates
import ClassicalFPP.SectionFourCompactFactorSeparation
import ClassicalFPP.SectionFourDefiningComodule
import ClassicalFPP.SectionFourRationalTangentComplexification

/-! The rational defining representation in the prescribed unitary coordinates. -/

noncomputable section
open Matrix Module WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionFour

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  (C : UnitaryMatrixCoordinates F)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "M" => UnitaryMatrixLie p q
local notation "V" => Fin (p + q) → ℂ

include C in
theorem unitaryCoordinate_pointsSeparate : AlgebraicPointsSeparate A := by
  intro x y h
  apply C.compact.coordinate.injective
  apply compactUnitaryProductAlgebraicPointsSeparate p q
  intro f
  exact h (f.comp C.compact.coordinate.toAlgHom)

private theorem unitaryBlockMatrix_mul
    (a a' : Matrix (Fin p) (Fin p) ℂ) (b b' : Matrix (Fin q) (Fin q) ℂ) :
    unitaryBlockDiagonal a b * unitaryBlockDiagonal a' b' =
      unitaryBlockDiagonal (a * a') (b * b') := by
  unfold unitaryBlockDiagonal
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

def unitaryCoordinatePointMatrix : WithConv (A →ₐ[ℂ] ℂ) →* M where
  toFun k := C.compactCoordinateMatrix.map k.ofConv
  map_one' := by
    rw [unitaryCompactCoordinateMatrix_eval]
    simp [unitaryBlockDiagonal]
  map_mul' k l := by
    simp only [unitaryCompactCoordinateMatrix_eval, toConv_ofConv, map_mul, Prod.fst_mul,
      Prod.snd_mul, Units.val_mul]
    exact (unitaryBlockMatrix_mul _ _ _ _).symm

theorem unitaryCoordinateMatrix_comul (i j : Fin (p + q)) :
    Coalgebra.comul (R := ℂ) (C.compactCoordinateMatrix i j) =
      ∑ r, C.compactCoordinateMatrix i r ⊗ₜ[ℂ] C.compactCoordinateMatrix r j := by
  apply tensor_eq_of_algebraicPoints (unitaryCoordinate_pointsSeparate C)
  intro l
  apply unitaryCoordinate_pointsSeparate C
  intro k
  have he (t : A ⊗[ℂ] A) : k (LinearMap.tensorComponent l.toLinearMap t) =
      Algebra.TensorProduct.lift k l (fun _ _ ↦ Commute.all _ _) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]
  rw [he, he, ← AlgHom.convMul_apply (toConv k) (toConv l)]
  have h := congrArg (fun T : M ↦ T i j)
    (map_mul (unitaryCoordinatePointMatrix C) (toConv k) (toConv l))
  simpa [unitaryCoordinatePointMatrix, Matrix.mul_apply] using h

theorem unitaryCoordinateMatrix_counit (i j : Fin (p + q)) :
    Coalgebra.counit (R := ℂ) (C.compactCoordinateMatrix i j) =
      if i = j then 1 else 0 := by
  have h := congrArg (fun T : M ↦ T i j) (map_one (unitaryCoordinatePointMatrix C))
  simpa [unitaryCoordinatePointMatrix, Matrix.one_apply] using h

def unitaryCoordinateDefiningRepresentation : RationalRepresentation A₀ V :=
  definingMatrixComodule C.compactCoordinateMatrix
    (unitaryCoordinateMatrix_comul C) (unitaryCoordinateMatrix_counit C)

theorem unitaryCoordinateDefiningRepresentation_coefficients :
    rationalDefiningCoefficientMatrix (unitaryCoordinateDefiningRepresentation C) =
      C.compactCoordinateMatrix :=
  definingMatrixComodule_coefficients _ _ _

theorem unitaryCoordinateDefiningRepresentation_point (k : A →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint k (unitaryCoordinateDefiningRepresentation C)) =
      C.compactCoordinateMatrix.map k := by
  have h := rationalDefiningPointMatrix_eq
    (unitaryCoordinateDefiningRepresentation C) (toConv k)
  rw [unitaryCoordinateDefiningRepresentation_coefficients] at h
  exact h

theorem unitaryCoordinateDefiningRepresentation_tangent
    (Z : AlgebraicGroupLieAlgebra ℂ A) :
    (letI := unitaryCoordinateDefiningRepresentation C;
      LinearMap.toMatrixAlgEquiv' (coactComponent (tangentFunctional A Z))) =
        C.lie (P.inclusion Z) := by
  letI := unitaryCoordinateDefiningRepresentation C
  change LinearMap.toMatrix' (coactComponent (tangentFunctional A Z)) = _
  rw [← rationalDefiningDifferentialMatrix_eq (unitaryCoordinateDefiningRepresentation C) Z]
  unfold rationalDefiningDifferentialMatrix
  rw [unitaryCoordinateDefiningRepresentation_coefficients, C.inclusion]
  ext i j
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [UnitaryMatrixCoordinates.compactCoordinateMatrix, unitaryBlockDiagonal, hi, hj]

end ClassicalFPP.SectionSix
