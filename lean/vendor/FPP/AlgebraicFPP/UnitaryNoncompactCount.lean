import AlgebraicFPP.UnitaryWeightHeight
import AlgebraicFPP.UnitaryAngularWeight

/-! The noncompact shift as a signed count of radical entries. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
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
namespace UnitaryBlockDatum
variable (d : UnitaryBlockDatum p q)

private theorem fibre_count {n r : ℕ} (f : Fin n → Fin r) (s : Fin r → ℕ)
    (h : ∀ k, (Finset.univ.filter (fun j ↦ f j = k)).card = s k)
    (P : Fin r → Prop) [DecidablePred P] :
    (∑ j, if P (f j) then (1 : ℂ) else 0) = ∑ k, if P k then (s k : ℂ) else 0 := by
  trans ∑ j, ∑ k, if f j = k then (if P k then (1 : ℂ) else 0) else 0
  · simp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter,Finset.sum_const,h]
  by_cases e : P k <;> simp [e]

/-- Count the entries of the opposite definite row with prescribed
block index. -/
def oppositeCount (i : I) (P : Fin d.length → Prop) [DecidablePred P] : ℂ :=
  ∑ j, if row p q i ≠ row p q j ∧ P (d.coordinateBlock j) then 1 else 0

theorem oppositeCount_top (hd : d.IsValid) (i : Fin p)
    (P : Fin d.length → Prop) [DecidablePred P] :
    d.oppositeCount ((a₁) i) P =
      ∑ k, if P k then ((d.block k).bottomSize : ℂ) else 0 := by
  unfold oppositeCount
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)),Fintype.sum_sum_type]
  simpa [row,coordinateBlock] using
    fibre_count d.bottomBlock (fun k ↦ (d.block k).bottomSize) hd.2.2.2.1 P

theorem oppositeCount_bottom (hd : d.IsValid) (j : Fin q)
    (P : Fin d.length → Prop) [DecidablePred P] :
    d.oppositeCount ((a₂) j) P =
      ∑ k, if P k then ((d.block k).topSize : ℂ) else 0 := by
  unfold oppositeCount
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)),Fintype.sum_sum_type]
  simpa [row,coordinateBlock] using
    fibre_count d.topBlock (fun k ↦ (d.block k).topSize) hd.2.2.1 P

/-- The difference between the two lowest weights is the signed
number of noncompact radical directions through the coordinate. -/
theorem matrixEntry_shift (hd : d.IsValid) (i : I) :
    d.lowestWeight.matrixEntry i =
      (d.angularWeight (finSumFinEquiv.symm i) : ℂ) +
        (d.oppositeCount i (fun k ↦ k < d.coordinateBlock i) -
          d.oppositeCount i (fun k ↦ d.coordinateBlock i < k)) := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective i
  cases i with
  | inl i =>
    rw [d.oppositeCount_top hd,d.oppositeCount_top hd]
    simp only [UnitaryWeight.matrixEntry,coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inl,
      ← d.angularWeight_top,Complex.ofReal_add,noncompactShift]
    simp [apply_ite (fun z : ℝ ↦ (z : ℂ))]
  | inr j =>
    rw [d.oppositeCount_bottom hd,d.oppositeCount_bottom hd]
    simp only [UnitaryWeight.matrixEntry,coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inr,
      ← d.angularWeight_bottom,Complex.ofReal_add,noncompactShift]
    simp [apply_ite (fun z : ℝ ↦ (z : ℂ))]

end UnitaryBlockDatum

end ClassicalFPP
