import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryUnitAxes
import AlgebraicFPP.UnitaryAxisNumbering
import AlgebraicFPP.UnitarySplitCompact

/-! Unitary diagonalization of the split Gram matrix with its prescribed block support. -/
noncomputable section
open Matrix ClassicalFPP.UnitaryRows
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
local notation "I" => Fin (p+q)

/-- An ordering of the split slots exists also for the empty datum. -/
def slotOrder : I ≃ d.SplitSlot :=
  Fintype.equivOfCardEq ((Fintype.card_congr (d.axisEquiv hd).symm).trans d.card_axes)

variable (o : Fin (p+q) ≃ d.SplitSlot)

/-- The columns are the normalized eigenvectors, in the order of
the compact coordinates. -/
def splitEigenbasis : UnitaryMatrixLie p q :=
  Matrix.of fun i j ↦ d.unitAxis o ((d.axisEquiv hd).symm j) i

theorem splitEigenbasis_orthogonal :
    (d.splitEigenbasis hd o)ᴴ * d.splitEigenbasis hd o = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply,splitEigenbasis,Matrix.of_apply,d.unitAxis_real]
  have h := d.unitAxis_dot o hd ((d.axisEquiv hd).symm i) ((d.axisEquiv hd).symm j)
  exact h.trans (if_congr (d.axisEquiv hd).symm.injective.eq_iff rfl rfl)

theorem splitEigenbasis_right :
    d.splitEigenbasis hd o * (d.splitEigenbasis hd o)ᴴ = 1 :=
  mul_eq_one_comm.mp (d.splitEigenbasis_orthogonal hd o)

theorem splitEigenbasis_gram :
    d.splitGram o * d.splitEigenbasis hd o =
      d.splitEigenbasis hd o * unitarySignatureMatrix p q := by
  rw [UnitaryMatrixCoordinates.BlockInductionCoordinates.signature_diagonal]
  apply Matrix.ext
  intro i j
  obtain ⟨a,rfl⟩ := (d.axisEquiv hd).surjective j
  rw [Matrix.mul_diagonal]
  have hr : UnitarySection.row p q (d.axisEquiv hd a) = !a.2.1 := d.axisIndex_row hd a
  rw [hr,Matrix.mul_apply]
  simp only [splitEigenbasis,Matrix.of_apply,Equiv.symm_apply_apply]
  have he := congrFun (d.unitAxis_gram o hd a) i
  rw [Pi.smul_apply,smul_eq_mul,mul_comm] at he
  have hs : (if !a.2.1 then (-1 : ℂ) else 1) = axisSign a.2.1 := by
    cases a.2.1 <;> simp [axisSign]
  rw [hs]
  exact he

theorem splitEigenbasis_support (i j : I) (h : d.coordinateBlock i ≠ (o j).1) :
    (d.splitEigenbasis hd o)ᴴ i j = 0 := by
  obtain ⟨a,rfl⟩ := (d.axisEquiv hd).surjective i
  have hi : d.coordinateBlock (d.axisEquiv hd a) = a.1 := d.axisIndex_block hd a
  rw [hi] at h
  rw [Matrix.conjTranspose_apply,splitEigenbasis,Matrix.of_apply,Equiv.symm_apply_apply,
    d.unitAxis_support o a j h.symm,star_zero]

end UnitaryBlockDatum

end ClassicalFPP
