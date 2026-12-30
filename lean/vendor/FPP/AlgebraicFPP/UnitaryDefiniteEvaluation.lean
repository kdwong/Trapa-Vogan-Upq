import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiniteCorner

/-! The normalized angular evaluation on every block, in both orders. -/
noncomputable section
open Matrix Finset ClassicalFPP.UnitaryRows
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  (o : Fin (p+q) ≃ d.SplitSlot)
local notation "I" => Fin (p+q)
open SpectralPolynomial.MatrixUnit
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]
local notation "J" => d.DefiniteAxis
local notation "Mat" => Matrix d.DefiniteAxis d.DefiniteAxis (Module.End ℝ Y)
local notation "c₀" => axisShift p q
namespace AxisLaws
variable {d} {E : Matrix d.DefiniteAxis d.DefiniteAxis (Module.End ℝ Y)} {v : Y} {t : Y →ₗ[ℝ] ℝ} (h : d.AxisLaws E v t)
  (r : Bool) (k : Fin d.length)
local notation "H" => (d.axisDecomposition r).piece k
local notation "B" => d.block k
local notation "U" => d.axisCorner r k E
local notation "R" => d.definiteRowAxis r k

include h o

theorem angular (hd : d.IsValid) :
    (d.axisRows r k).Angular U (B).padded ((B).rowOffset r) t v := by
  let L := d.axisRows r k
  change L.Angular U (B).padded ((B).rowOffset r) t v
  have hb := hd.1 k
  have hm := hb.2.1
  have hcount : blockRowSize (!r) B ≤ blockRowSize r B + 1 ∧
      blockRowSize r B ≤ blockRowSize (!r) B + 1 := by
    cases he : (B).shape <;> cases r <;> simp [he,blockRowSize] at hm ⊢ <;> omega
  have hn : (!r) ≠ r := by cases r <;> decide
  refine ⟨hcount.1,hcount.2,(B).padded_last r,fun h ↦ ((B).rowOffset_size hb r h).2,
    ?_,h.normalize,?_,?_,?_,?_⟩
  · intro h₁
    have he := ((B).rowOffset_size hb (!r) (by simpa using h₁)).2
    rw [UnitaryBlock.rowOffset_neg] at he
    exact (sub_eq_zero.mp he).symm
  · intro i j
    rw [show L.src i = R (!r) i from rfl,show L.src j = R (!r) j from rfl,
      h.row_scalar o,UnitaryBlock.rowOffset_neg]
  · intro i j
    rw [Rows.swap_src,Rows.swap_src,show L.dst i = R r i from rfl,
      show L.dst j = R r j from rfl,h.row_scalar o,sub_sub_cancel]
  · exact h.rows_triangular o r k (!r) r hn L (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact h.rows_triangular o r k r (!r) hn.symm L.swap (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem block_evaluation (hd : d.IsValid) :
    d.HasBlockEvaluation r (d.axisDecomposition r) (E + (-c₀) • 1) v t := by
  intro j
  obtain ⟨hs,ht⟩ := d.axisRows_partition r j
  exact ⟨d.axisRows r j,hs,ht,h.angular o r j hd⟩

end AxisLaws

end UnitaryBlockDatum

end ClassicalFPP
