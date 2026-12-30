import AlgebraicFPP.UnitaryDefinitePairing

/-! Change of coordinates from the split basis to the two definite rows. -/
noncomputable section
open Matrix Finset ClassicalFPP.UnitaryRows
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  (o : Fin (p+q) ≃ d.SplitSlot)
local notation "I" => Fin (p+q)

def columnsMatrix : Matrix (I) d.DefiniteAxis ℂ :=
  Matrix.of fun i a ↦ d.axisColumn o a i

def dualsMatrix : Matrix d.DefiniteAxis (I) ℂ :=
  Matrix.of fun a i ↦ d.axisDual o a i

theorem duals_columns (hd : d.IsValid) :
    d.dualsMatrix o * d.columnsMatrix o = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact d.axis_dual_dot o hd i j

theorem card_axes (d : UnitaryBlockDatum p q) :
    Fintype.card d.DefiniteAxis = Fintype.card d.SplitSlot := by
  unfold DefiniteAxis SplitSlot
  simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.sum_bool]
  simp [blockRowSize,add_comm]

theorem columns_duals (hd : d.IsValid) :
    d.columnsMatrix o * d.dualsMatrix o = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq d.DefiniteAxis (I) ℂ ((d.card_axes).trans (Fintype.card_congr o.symm))).mp
    (d.duals_columns o hd)

theorem axis_gram_paired (a : d.DefiniteAxis) (ha : d.axisPaired a) :
    d.splitGram o *ᵥ d.axisColumn o a = axisSign a.2.1 • d.axisColumn o a ∧
      d.axisDual o a ᵥ* d.splitGram o = axisSign a.2.1 • d.axisDual o a := by
  let i : Fin (min (d.block a.1).topSize (d.block a.1).bottomSize) := ⟨a.2.2.val,ha⟩
  let z := UnitaryDeterminant.paired d o a.1
  have h : d.axisColumn o a = z.vector (axisSign a.2.1) i := by
    rw [axisColumn,if_pos ha]
    have e : d.axisPoint o a = z.first i := rfl
    rw [e,show d.mirror o (z.first i) = z.last i from UnitaryDeterminant.mirror_first d o _ _]
    rfl
  obtain ⟨hl,hr⟩ := UnitaryDeterminant.gram_vector d o a.1 (axisSign_sq a.2.1) i
  constructor
  · rw [h]; exact hl
  rw [axisDual,Matrix.smul_vecMul,h,hr,smul_comm]

end UnitaryBlockDatum

end ClassicalFPP
