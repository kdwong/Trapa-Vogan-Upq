import AlgebraicFPP.UnitaryNoncompactCount

/-! Cancellation of the compact exterior shift against the normalized radical trace. -/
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

/-- The trace on the compact directions in the nilradical. -/
def compactSum (b : (I) → ℂ) : ℂ :=
  ∑ i, ∑ j, if row p q i = row p q j ∧ d.coordinateBlock j < d.coordinateBlock i
    then b i - b j else 0

/-- The trace on the full nilradical. -/
def radicalSum (b : (I) → ℂ) : ℂ :=
  ∑ i, ∑ j, if d.coordinateBlock j < d.coordinateBlock i then b i - b j else 0

theorem opposite_trace (b : (I) → ℂ) :
    (∑ i, (d.oppositeCount i (fun k ↦ k < d.coordinateBlock i) -
      d.oppositeCount i (fun k ↦ d.coordinateBlock i < k)) * b i) =
        d.radicalSum b - d.compactSum b := by
  let f (i j : I) := row p q i ≠ row p q j ∧ d.coordinateBlock j < d.coordinateBlock i
  let g (i j : I) := row p q i ≠ row p q j ∧ d.coordinateBlock i < d.coordinateBlock j
  change (∑ i, ((∑ j, if f i j then (1:ℂ) else 0) -
    ∑ j, if g i j then (1:ℂ) else 0) * b i) = _
  simp only [sub_mul,Finset.sum_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ if g i j then b i else 0)]
  unfold radicalSum compactSum
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : row p q i = row p q j
  · simp [f,g,h]
  by_cases e : d.coordinateBlock j < d.coordinateBlock i <;> simp [f,g,h,Ne.symm h,e]

/-- The exterior grade and the highest compact weight give exactly
the angular character plus the normalizing determinant. -/
theorem lowest_diagonal_identity (hd : d.IsValid) (b : (I) → ℂ) :
    d.compactSum b + (∑ i, d.lowestWeight.matrixEntry i * b i) =
      d.angularTrace 0 (Matrix.diagonal b) + d.radicalSum b := by
  have ht : d.angularTrace 0 (Matrix.diagonal b) =
      ∑ i, (d.angularWeight (finSumFinEquiv.symm i) : ℂ) * b i := by
    simp [angularTrace,PolarRestriction.weightedTrace]
  simp only [ht,d.matrixEntry_shift hd,add_mul,Finset.sum_add_distrib]
  rw [d.opposite_trace b]
  abel

end UnitaryBlockDatum

end ClassicalFPP
