import AlgebraicFPP.UnitaryOrientationInduction
import AlgebraicFPP.UnitaryMinimumCost

/-! Block values of compact rows and reflection of the orientation offset. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

variable (d : UnitaryBlockDatum p q)

def topRowValue (k : Fin d.length) : ℝ :=
  (d.block k).content - d.rhoRadical k + (d.block k).orientationOffset +
    d.noncompactShift true k

def bottomRowValue (k : Fin d.length) : ℝ :=
  (d.block k).content - d.rhoRadical k - (d.block k).orientationOffset +
    d.noncompactShift false k

theorem orient_offset (s : Fin d.length → Bool) (k : Fin d.length) :
    ((d.orient s).block k).orientationOffset =
      if s k then -(d.block k).orientationOffset else (d.block k).orientationOffset := by
  simp only [orient,UnitaryBlock.orientationOffset,UnitaryBlock.reversed]
  cases s k <;> cases (d.block k).shape <;> simp

theorem orient_top_row (hd : d.IsValid) (s : Fin d.length → Bool) (k : Fin d.length) :
    (d.orient s).topRowValue k =
      if s k then 2 * (d.costGrade k - rowContribution d.topBlock k) - d.topRowValue k
        else d.topRowValue k := by
  change (d.block k).content - d.rhoRadical k + ((d.orient s).block k).orientationOffset +
    d.noncompactShift true k = _
  rw [d.orient_offset]
  unfold topRowValue
  split
  · linarith only [(d.costGrade_rows hd k).1]
  · rfl

theorem orient_bottom_row (hd : d.IsValid) (s : Fin d.length → Bool) (k : Fin d.length) :
    (d.orient s).bottomRowValue k =
      if s k then 2 * (d.costGrade k - rowContribution d.bottomBlock k) - d.bottomRowValue k
        else d.bottomRowValue k := by
  change (d.block k).content - d.rhoRadical k - ((d.orient s).block k).orientationOffset +
    d.noncompactShift false k = _
  rw [d.orient_offset]
  unfold bottomRowValue
  split
  · linarith only [(d.costGrade_rows hd k).2]
  · rfl

theorem orient_block_trace (hd : d.IsValid) (s : Fin d.length → Bool) (k : Fin d.length) :
    ((d.block k).topSize : ℝ) * (d.orient s).topRowValue k +
      ((d.block k).bottomSize : ℝ) * (d.orient s).bottomRowValue k =
    ((d.block k).topSize : ℝ) * d.topRowValue k +
      ((d.block k).bottomSize : ℝ) * d.bottomRowValue k := by
  have h : (d.block k).topSize = (d.block k).bottomSize ∨
      (d.block k).orientationOffset = 0 := by
    have hs := (hd.1 k).2.1
    unfold UnitaryBlock.orientationOffset
    cases e : (d.block k).shape <;> rw [e] at hs <;> first | exact Or.inl hs | exact Or.inr rfl
  let x := (d.block k).content - d.rhoRadical k
  let t := ((d.orient s).block k).orientationOffset
  change ((d.block k).topSize : ℝ) * (x + t + d.noncompactShift true k) +
    ((d.block k).bottomSize : ℝ) * (x - t + d.noncompactShift false k) = _
  dsimp only [x,t,topRowValue,bottomRowValue]
  rcases h with h|h
  · rw [h]
    ring
  rw [d.orient_offset,h,neg_zero,ite_self]

end UnitaryBlockDatum

end ClassicalFPP
