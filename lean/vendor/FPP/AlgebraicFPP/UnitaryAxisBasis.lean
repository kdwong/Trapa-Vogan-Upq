import AlgebraicFPP.UnitaryAxisSignature

/-! The definite change of basis in the original matrix coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitarySection UnitaryBlockDatum UnitaryRows
local notation "J" => d.DefiniteAxis

def axisColumns : Matrix (I) (J) ℂ := (Q.splitBasis : M) * d.columnsMatrix Q.order
def axisDuals : Matrix (J) (I) ℂ := d.dualsMatrix Q.order * (Q.splitBasis : M)⁻¹

theorem axisColumns_duals (hd : d.IsValid) :
    Q.axisColumns * Q.axisDuals = 1 := by
  rw [axisColumns,axisDuals,← Matrix.mul_assoc,Matrix.mul_assoc _ (d.columnsMatrix _),
    d.columns_duals Q.order hd,Matrix.mul_one,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)]

theorem axisDuals_columns (hd : d.IsValid) :
    Q.axisDuals * Q.axisColumns = 1 := by
  rw [axisDuals,axisColumns,← Matrix.mul_assoc,Matrix.mul_assoc _ ((Q.splitBasis : M)⁻¹),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit),
    Matrix.mul_one,d.duals_columns Q.order hd]

theorem axis_basis_entry (u v : J) (i j : I) :
    C.lie (Q.axisUnit u v) i j = Q.axisColumns i u * Q.axisDuals v j := by
  let b : M := Q.splitBasis
  have hb : b * b⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
  have e : b⁻¹ * C.lie (Q.axisUnit u v) * b = Q.axisMatrix u v := Q.split_axis u v
  have he : C.lie (Q.axisUnit u v) = b * Q.axisMatrix u v * b⁻¹ := by
    rw [← e,← mul_assoc,← mul_assoc,hb,one_mul,mul_assoc,hb,mul_one]
  rw [he,axisMatrix,mul_vecMulVec,vecMulVec_mul]
  rfl

theorem axisColumns_support (hd : d.IsValid) (u : J) (i : I)
    (hi : Q.axisColumns i u ≠ 0) :
    d.coordinateBlock i = u.1 ∧ (!(row p q i)) = u.2.1 := by
  have e := congrArg (fun Z : Matrix (J) (J) ℂ ↦ Z u u) (Q.axisDuals_columns hd)
  rw [Matrix.mul_apply,Matrix.one_apply,if_pos rfl] at e
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  have h : C.lie (Q.axisUnit u u) i j ≠ 0 := by
    rw [Q.axis_basis_entry]
    exact mul_ne_zero hi (left_ne_zero_of_mul hj)
  exact ⟨(Q.axis_support _ _ _ _ h).1,(Q.axis_rows hd _ _ _ _ h).1⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
