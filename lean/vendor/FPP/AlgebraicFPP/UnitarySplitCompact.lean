import AlgebraicFPP.UnitaryCompactProjection
import AlgebraicFPP.Symplectic.BlockBasisChange

/-! The compact Lie algebra in the two defining bases. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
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

open UnitarySection

/-- The involution defining the two definite subspaces in the
original basis. -/
theorem signature_diagonal (p q : ℕ) :
    unitarySignatureMatrix p q =
      diagonal (fun i ↦ if UnitarySection.row p q i then (-1 : ℂ) else 1) := by
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  have he (i j : Fin p ⊕ Fin q) : e i = e j ↔ i = j := e.injective.eq_iff
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [diagonal_apply,he]
  cases i <;> cases j <;>
    simp [unitarySignatureMatrix,unitaryBlockDiagonal,UnitarySection.row,e,Matrix.one_apply] <;> split <;> simp

theorem compact_signature (X : M) :
    X ∈ UnitarySection.compact (UnitarySection.row p q) ↔
      unitarySignatureMatrix p q * X * unitarySignatureMatrix p q = X := by
  rw [signature_diagonal]
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    rw [mul_diagonal,diagonal_mul]
    by_cases he : UnitarySection.row p q i = UnitarySection.row p q j
    · rw [he]
      split <;> simp
    rw [h i j he,mul_zero,zero_mul]
  intro h i j he
  have hh := congrArg (fun Y : M ↦ Y i j) h
  rw [mul_diagonal,diagonal_mul] at hh
  cases hi : UnitarySection.row p q i <;> cases hj : UnitarySection.row p q j <;>
    simp [hi,hj] at he hh <;> linear_combination -(1 / 2 : ℂ) * hh

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-- The compact algebra of the Levi in split coordinates is precisely
the fixed subalgebra of conjugation by the signed reflection. -/
theorem compact_split_iff (X : Q.levi) :
    (∃ D, Q.leviPair.inclusion D = X) ↔
      d.splitGram Q.order * Q.splitCoordinates X.val * d.splitGram Q.order =
        Q.splitCoordinates X.val := by
  have hG : d.splitGram Q.order =
      (Q.splitBasis : M)⁻¹ * unitarySignatureMatrix p q * (Q.splitBasis : M) := by
    rw [Matrix.inv_eq_left_inv Q.orthonormal,Q.hermitian]
  rw [Q.compact_levi,compact_signature,hG]
  change _ ↔ _ * ((Q.splitBasis : M)⁻¹ * C.lie X.val * (Q.splitBasis : M)) * _ = _
  rw [ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,
    ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul]
  exact (conjugateBasis Q.splitBasis).injective.eq_iff.symm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
