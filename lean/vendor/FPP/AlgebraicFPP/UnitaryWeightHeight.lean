import AlgebraicFPP.UnitaryBlockHeight
import AlgebraicFPP.UnitaryRowSupport

/-! The ordering and constancy of the compact rows on the block grading. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates

variable {p q : ℕ}
local notation "I" => Fin (p+q)
local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))

/-- The coordinates of a compact weight in the full defining matrix. -/
def UnitaryWeight.matrixEntry (μ : UnitaryWeight p q) (i : I) : ℂ :=
  (Sum.elim μ.top μ.bottom (finSumFinEquiv.symm i) : ℝ)

namespace UnitaryBlockDatum
variable (d : UnitaryBlockDatum p q)

theorem height_antitone (hd : d.IsValid) (i j : I)
    (hs : row p q i = row p q j) (h : i < j) : blockHeight d j ≤ blockHeight d i := by
  let e : Fin p ⊕ Fin q ≃ I := finSumFinEquiv
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  rcases u with u|u <;> rcases v with v|v <;>
    simp only [e,UnitarySection.row,coordinateBlock,blockHeight,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,
      Nat.cast_le] at hs ⊢
  · change d.topBlock v ≤ d.topBlock u
    apply hd.2.2.2.2.1
    simp only [e,finSumFinEquiv_apply_left] at h
    exact (show u < v from h).le
  · contradiction
  · contradiction
  change d.bottomBlock v ≤ d.bottomBlock u
  apply hd.2.2.2.2.2.1
  simp only [e,finSumFinEquiv_apply_right,Fin.natAdd_lt_natAdd_iff] at h
  exact h.le

theorem lowest_on_equal_height (i j : I)
    (hs : row p q i = row p q j) (h : blockHeight d i = blockHeight d j) :
    d.lowestWeight.matrixEntry i = d.lowestWeight.matrixEntry j := by
  have hc : d.coordinateBlock i = d.coordinateBlock j :=
    Fin.ext (Nat.cast_injective (R := ℝ) h)
  let e : Fin p ⊕ Fin q ≃ I := finSumFinEquiv
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  rcases u with u|u <;> rcases v with v|v <;>
    simp only [e,UnitarySection.row,coordinateBlock,UnitaryWeight.matrixEntry,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr] at hs hc ⊢
  · simp only [lowestWeight,hc]
  · contradiction
  · contradiction
  simp only [lowestWeight,hc]

end UnitaryBlockDatum

end ClassicalFPP
