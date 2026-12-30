import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisOperators

/-! Signatures of the complete system of definite matrix units. -/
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

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

theorem axis_signatures (hd : d.IsValid) (u v : J) :
    let X := C.lie (Q.axisUnit u v)
    unitarySignatureMatrix p q * X = axisSign u.2.1 • X ∧
      X * unitarySignatureMatrix p q = axisSign v.2.1 • X := by
  let e := conjugateBasis Q.splitBasis
  have hm (X Y : M) : e (X * Y) = e X * e Y :=
    (ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul Q.splitBasis X Y).symm
  have hG : e (unitarySignatureMatrix p q) = d.splitGram Q.order := by
    change (Q.splitBasis : M)⁻¹ * unitarySignatureMatrix p q * (Q.splitBasis : M) = _
    rw [Matrix.inv_eq_left_inv Q.orthonormal,Q.hermitian]
  let X := C.lie (Q.axisUnit u v)
  have hu : e X = Q.axisMatrix u v := Q.split_axis u v
  change unitarySignatureMatrix p q * X = axisSign u.2.1 • X ∧
    X * unitarySignatureMatrix p q = axisSign v.2.1 • X
  constructor
  · apply (show Function.Injective (fun Y : M ↦ e Y) from e.injective)
    dsimp only
    rw [hm,hG,map_smul,hu,axisMatrix,mul_vecMulVec,(d.axis_gram Q.order hd u).1,smul_vecMulVec]
  apply (show Function.Injective (fun Y : M ↦ e Y) from e.injective)
  dsimp only
  rw [hm,hG,map_smul,hu,axisMatrix,vecMulVec_mul,(d.axis_gram Q.order hd v).2,vecMulVec_smul]

theorem axis_rows (hd : d.IsValid) (u v : J) (i j : I)
    (h : C.lie (Q.axisUnit u v) i j ≠ 0) :
    (!(row p q i)) = u.2.1 ∧ (!(row p q j)) = v.2.1 := by
  obtain ⟨hl,hr⟩ := Q.axis_signatures hd u v
  have h₁ := congrArg (fun A : M ↦ A i j) hl
  have h₂ := congrArg (fun A : M ↦ A i j) hr
  rw [signature_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul] at h₁
  rw [signature_diagonal,mul_diagonal,Matrix.smul_apply,smul_eq_mul,mul_comm] at h₂
  have he (a : I) : axisSign (!(row p q a)) = if row p q a then -1 else 1 := by
    cases row p q a <;> simp [axisSign]
  exact ⟨axisSign_injective ((he i).trans (mul_right_cancel₀ h h₁)),
    axisSign_injective ((he j).trans (mul_right_cancel₀ h h₂))⟩

theorem axis_trace (hd : d.IsValid) (u v : J) :
    Matrix.trace (C.lie (Q.axisUnit u v)) = if u = v then 1 else 0 := by
  have he : Matrix.trace (C.lie (Q.axisUnit u v)) = Matrix.trace (Q.axisMatrix u v) := by
    rw [← Q.split_axis]
    change _ = Matrix.trace ((Q.splitBasis : M)⁻¹ * C.lie (Q.axisUnit u v) * (Q.splitBasis : M))
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit),Matrix.one_mul]
  rw [he,axisMatrix,trace_vecMulVec,dotProduct_comm,d.axis_dual_dot Q.order hd]
  simp [eq_comm]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
