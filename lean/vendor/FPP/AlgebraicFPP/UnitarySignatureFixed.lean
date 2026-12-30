import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryRowSupport
import ClassicalFPP.PairedMatrixRoots

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix SectionSix
variable {p q : ℕ}
local notation "J" => unitarySignatureMatrix p q

/-- The signature matrix is diagonal in the fixed order of the two blocks. -/
theorem signature_diagonal (p q : ℕ) :
    unitarySignatureMatrix p q =
      diagonal (fun i ↦ -rowSign (UnitarySection.row p q i)) := by
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [diagonal_apply,e.injective.eq_iff]
  cases i <;> cases j <;> simp [unitarySignatureMatrix,unitaryBlockDiagonal,
    UnitarySection.row,e,rowSign,one_apply] <;> split <;> simp_all

/-- The fixed points of the complexified Cartan involution are
precisely the two diagonal blocks. -/
theorem signature_fixed (X : UnitaryMatrixLie p q) :
    X ∈ UnitarySection.compact (UnitarySection.row p q) ↔ (J) * X * (J) = X := by
  have he : (J) * X * (J) = matrixTheta (UnitarySection.row p q) X := by
    ext i j
    rw [signature_diagonal,mul_diagonal,diagonal_mul]
    unfold matrixTheta
    ring
  rw [he,matrixTheta_eq_self_iff]
  rfl

theorem signature_commutes (X : UnitaryMatrixLie p q)
    (h : X ∈ UnitarySection.compact (UnitarySection.row p q)) :
    Commute (J) X := by
  change (J) * X = X * (J)
  rw [signature_diagonal]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases he : UnitarySection.row p q i = UnitarySection.row p q j
  · rw [he,mul_comm]
  · rw [h i j he,zero_mul,mul_zero]

end ClassicalFPP.CompactFactor
