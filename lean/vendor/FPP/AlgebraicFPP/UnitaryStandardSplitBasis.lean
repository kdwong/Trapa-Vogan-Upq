import AlgebraicFPP.UnitarySplitEigenbasis

/-! Construction of the maximally split basis from the block sizes. -/
noncomputable section
open Matrix ClassicalFPP.UnitaryRows
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)
local notation "I" => Fin (p+q)

/-- An orthonormal split basis, supported in the prescribed blocks
and having the signed antidiagonal Hermitian form. -/
structure StandardSplitBasis where
  order : Fin (p+q) ≃ d.SplitSlot
  matrix : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ
  orthonormal : (matrix : UnitaryMatrixLie p q)ᴴ * (matrix : UnitaryMatrixLie p q) = 1
  hermitian : (matrix : UnitaryMatrixLie p q)ᴴ *
    unitarySignatureMatrix p q * (matrix : UnitaryMatrixLie p q) = d.splitGram order
  support : ∀ i j, d.coordinateBlock i ≠ (order j).1 →
    (matrix : UnitaryMatrixLie p q) i j = 0

def standardSplitBasis (hd : d.IsValid) : d.StandardSplitBasis := by
  let o := d.slotOrder hd
  let e := d.splitEigenbasis hd o
  let s : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ :=
    ⟨eᴴ,e,d.splitEigenbasis_orthogonal hd o,d.splitEigenbasis_right hd o⟩
  refine ⟨o,s,?_,?_,d.splitEigenbasis_support hd o⟩
  · change (eᴴ)ᴴ * eᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact d.splitEigenbasis_right hd o
  change (eᴴ)ᴴ * unitarySignatureMatrix p q * eᴴ = _
  rw [Matrix.conjTranspose_conjTranspose,← d.splitEigenbasis_gram hd o,
    Matrix.mul_assoc,d.splitEigenbasis_right hd o,Matrix.mul_one]

end UnitaryBlockDatum

end ClassicalFPP
