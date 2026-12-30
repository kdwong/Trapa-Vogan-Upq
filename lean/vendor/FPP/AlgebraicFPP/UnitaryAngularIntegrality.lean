import AlgebraicFPP.UnitaryAngularWeight

/-! Integrality of the angular characters on the compact rows. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

theorem noncompactShift_integral (r : Bool) (k : Fin d.length) :
    ∃ j : ℤ, d.noncompactShift r k = j := by
  let sz (j : Fin d.length) := if r then (d.block j).bottomSize else (d.block j).topSize
  refine ⟨(∑ j, if j < k then (sz j : ℤ) else 0) -
    ∑ j, if k < j then (sz j : ℤ) else 0, ?_⟩
  simp [noncompactShift,sz]

theorem angular_integral (hd : d.IsValid) (i : Fin p ⊕ Fin q) :
    ∃ j : ℤ, d.angularWeight i = j := by
  have h := hd.2.2.2.2.2.2
  cases i with
  | inl i =>
    obtain ⟨j,hj⟩ := h.2.2.1 i
    obtain ⟨l,hl⟩ := d.noncompactShift_integral true (d.topBlock i)
    refine ⟨j-l, ?_⟩
    rw [Int.cast_sub,← hj,← hl,← d.angularWeight_top]
    ring
  | inr i =>
    obtain ⟨j,hj⟩ := h.2.2.2 i
    obtain ⟨l,hl⟩ := d.noncompactShift_integral false (d.bottomBlock i)
    refine ⟨j-l, ?_⟩
    rw [Int.cast_sub,← hj,← hl,← d.angularWeight_bottom]
    ring

/-- The compact weight on one block, before adding the contribution
from the noncompact roots of the nilradical. -/
def angularRow (k : Fin d.length) :
    UnitaryWeight (d.block k).topSize (d.block k).bottomSize :=
  ⟨fun _ ↦ d.leviContent k + (d.block k).orientationOffset,
   fun _ ↦ d.leviContent k - (d.block k).orientationOffset⟩

theorem angularRow_integral (hd : d.IsValid) (k : Fin d.length) :
    (d.angularRow k).IsDominantIntegral := by
  refine ⟨antitone_const,antitone_const,?_,?_⟩
  · intro i
    have hp : 0 < (Finset.univ.filter fun j ↦ d.topBlock j = k).card := by
      rw [hd.2.2.1 k]
      exact Fin.pos i
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
    have h := d.angular_integral hd (.inl j)
    simpa only [angularWeight,Sum.elim_inl,(Finset.mem_filter.mp hj).2,angularRow] using h
  · intro i
    have hp : 0 < (Finset.univ.filter fun j ↦ d.bottomBlock j = k).card := by
      rw [hd.2.2.2.1 k]
      exact Fin.pos i
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
    have h := d.angular_integral hd (.inr j)
    simpa only [angularWeight,Sum.elim_inr,(Finset.mem_filter.mp hj).2,angularRow] using h

theorem offset_zero_of_unbalanced (hd : d.IsValid) (k : Fin d.length)
    (hne : (d.block k).topSize ≠ (d.block k).bottomSize) :
    (d.block k).orientationOffset = 0 := by
  have h := (hd.1 k).2.1
  cases e : (d.block k).shape <;> simp [UnitaryBlock.orientationOffset,e] at h ⊢ <;>
    exact (hne h).elim

end UnitaryBlockDatum

end ClassicalFPP
