import AlgebraicFPP.UnitaryAngularIntegrality
import AlgebraicFPP.UnitaryRowCost

/-! Minimal compact norm at a fixed infinitesimal central character. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- Sum of the compact coordinates of a weight. -/
def coordinateSum {a b : ℕ} (μ : UnitaryWeight a b) : ℝ :=
  (∑ i, μ.top i) + ∑ i, μ.bottom i

theorem angularRow_sum (hd : d.IsValid) (k : Fin d.length) :
    coordinateSum (d.angularRow k) =
      ((d.block k).topSize + (d.block k).bottomSize : ℝ) * d.leviContent k := by
  simp only [coordinateSum,angularRow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  by_cases h : (d.block k).topSize = (d.block k).bottomSize
  · rw [h]
    ring
  · rw [d.offset_zero_of_unbalanced hd k h]
    ring

/-- On every block the angular weight has least compact norm among
dominant integral weights with the same central character. -/
theorem angularRow_minimal (hd : d.IsValid) (k : Fin d.length)
    (μ : UnitaryWeight (d.block k).topSize (d.block k).bottomSize)
    (hμ : μ.IsDominantIntegral)
    (hs : coordinateSum μ =
      ((d.block k).topSize + (d.block k).bottomSize : ℝ) * d.leviContent k) :
    (d.angularRow k).cost ≤ μ.cost := by
  let a := d.leviContent k + (d.block k).orientationOffset
  let b := d.leviContent k - (d.block k).orientationOffset
  have hab : a - 1 ≤ b ∧ b ≤ a + 1 := by
    dsimp only [a,b,UnitaryBlock.orientationOffset]
    cases (d.block k).shape <;> constructor <;> linarith
  have h := d.angularRow_integral hd k
  have ht := UnitaryWeight.row_cost μ.top hμ.1 hμ.2.2.1 a b h.2.2.1 hab
  have hb := UnitaryWeight.row_cost μ.bottom hμ.2.1 hμ.2.2.2 b a h.2.2.2
    ⟨by linarith [hab.2], by linarith [hab.1]⟩
  rw [← d.angularRow_sum hd k] at hs
  simp only [coordinateSum,angularRow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hs
  have he : (a+b) * ((∑ i, μ.top i) - (d.block k).topSize * a) +
      (b+a) * ((∑ i, μ.bottom i) - (d.block k).bottomSize * b) = 0 := by
    change (∑ i, μ.top i) + (∑ i, μ.bottom i) =
      (d.block k).topSize * a + (d.block k).bottomSize * b at hs
    linear_combination (a+b) * hs
  unfold UnitaryWeight.cost
  dsimp only [a,b] at ht hb he
  dsimp only [angularRow]
  linarith only [ht,hb,he]

end UnitaryBlockDatum

end ClassicalFPP
