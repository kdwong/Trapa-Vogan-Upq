import AlgebraicFPP.Symplectic.UnitaryFlagElement
import AlgebraicFPP.Symplectic.PresentedInnerAction
import ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-! Reindexing the compact axes and the split basis for the dual datum. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open UnitaryCompactCoordinates
local notation "W" => (flagElement p q : UnitaryMatrixLie p q)
local notation "π" => reverseRows p q

open private ClassicalFPP.SectionFour.unitaryBlockDiagonal_commutes_signature
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

theorem flag_square (p q : ℕ) : (flagElement p q).val * (flagElement p q).val = 1 :=
  reverseRows_square p q

theorem flag_commute (p q : ℕ) :
    (flagElement p q).val * unitarySignatureMatrix p q =
      unitarySignatureMatrix p q * (flagElement p q).val := by
  rw [← flagElement_rows]
  exact ClassicalFPP.SectionFour.unitaryBlockDiagonal_commutes_signature _ _

/-- The compact point reversing both rows. -/
def flagPoint (C : UnitaryMatrixCoordinates F) : Kpts :=
  C.compact.points.symm (flagReversal p,flagReversal q)

theorem point_flag (C : UnitaryMatrixCoordinates F) :
    C.compact.points C.flagPoint = (flagReversal p,flagReversal q) :=
  C.compact.points.apply_symm_apply _

theorem flag_inv (C : UnitaryMatrixCoordinates F) : C.flagPoint⁻¹ = C.flagPoint := by
  apply C.compact.points.injective
  rw [C.compact.points.map_inv C.flagPoint,point_flag]
  exact Prod.ext (Units.ext rfl) (Units.ext rfl)

theorem flag_adjoint (C : UnitaryMatrixCoordinates F) (x : g) :
    C.lie (R.adjointEquiv C.flagPoint x) = W * C.lie x * W := by
  rw [R.adjointEquiv_apply,C.adjoint,point_flag]
  have he (m : ℕ) : ((flagReversal m).val)⁻¹ = (flagReversal m).val := by
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rfl
  simp only [he,flagElement_rows]

theorem flag_adjoint_entry (C : UnitaryMatrixCoordinates F) (x : g) (i j : Fin (p+q)) :
    C.lie (R.adjointEquiv C.flagPoint x) i j = C.lie x (π i) (π j) := by
  rw [C.flag_adjoint,flagElement_both]

namespace BlockInductionCoordinates

def dualBasis : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ := flagElement p q * Q.splitBasis

theorem dualBasis_eq : Q.dualBasis.val = W * Q.splitBasis.val := rfl

theorem dualBasis_orthonormal : Q.dualBasis.val.conjTranspose * Q.dualBasis.val = 1 := by
  rw [dualBasis_eq,Matrix.conjTranspose_mul,flagElement_star,
    Matrix.mul_assoc,← Matrix.mul_assoc W W,flag_square,Matrix.one_mul]
  exact Q.orthonormal

theorem dualBasis_hermitian :
    Q.dualBasis.val.conjTranspose * J * Q.dualBasis.val =
      d.dual.splitGram (Q.order.trans d.dualSlots.symm) := by
  rw [dualBasis_eq,Matrix.conjTranspose_mul,flagElement_star,Matrix.mul_assoc _ W J,
    flag_commute,Matrix.mul_assoc _ (J * W),Matrix.mul_assoc J W,← Matrix.mul_assoc W W,
    flag_square,Matrix.one_mul,← Matrix.mul_assoc,d.dualGram]
  exact Q.hermitian

theorem dualBasis_support (i j : Fin (p+q))
    (h : d.dual.coordinateBlock i ≠ (Q.order.trans d.dualSlots.symm j).1) :
    Q.dualBasis.val i j = 0 := by
  rw [dualBasis_eq,flagElement_mul]
  apply Q.support
  intro he
  apply h
  rw [Equiv.trans_apply,d.dualSlot_fst,← he,← reverseRows_block,reverseRows_twice]

/-- The two changes of basis cancel on the split Cartan. -/
theorem dualBasis_matrix (T : M) :
    (Q.dualBasis.val)⁻¹ * (W * T * W) * Q.dualBasis.val =
      (Q.splitBasis.val)⁻¹ * T * Q.splitBasis.val := by
  rw [Matrix.inv_eq_left_inv Q.dualBasis_orthonormal,Matrix.inv_eq_left_inv Q.orthonormal,
    dualBasis_eq,Matrix.conjTranspose_mul,flagElement_star]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W W,flag_square,Matrix.one_mul,
    ← Matrix.mul_assoc W W,flag_square,Matrix.one_mul]

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
