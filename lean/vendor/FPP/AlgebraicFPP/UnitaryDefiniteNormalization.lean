import AlgebraicFPP.UnitaryDefiniteTraceWeight
import AlgebraicFPP.SpectralDecomposition

/-! The normalized shift in a block of the matrix of generators. -/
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

open SpectralPolynomial.MatrixUnit

/-- The row labels in the matrix calculation record the row to be
raised by true, independently of the original ordering of the two rows. -/
def axisDecomposition (r : Bool) : Decomposition d.DefiniteAxis (Fin d.length) :=
  ⟨fun a ↦ a.1,fun a ↦ decide (a.2.1 = r)⟩

def axisShift (p q : ℕ) : ℝ := (((p+q : ℕ) : ℝ)-1)/2

theorem above_count (r : Bool) (k : Fin d.length) :
    (((d.axisDecomposition r).above k).card : ℝ) =
      ∑ j, if k < j then ((d.block j).topSize : ℝ) + (d.block j).bottomSize else 0 := by
  rw [Decomposition.above]
  change ((univ.filter (fun a : d.DefiniteAxis ↦ k < a.1)).card : ℝ) = _
  rw [← sum_boole]
  unfold DefiniteAxis
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma,Fintype.sum_bool]
  by_cases e : k < j <;> simp [e,blockRowSize,add_comm]

include o in
theorem axis_normalization (r : Bool) (k : Fin d.length) :
    d.leviContent k + 2*d.rhoRadical k +
        ((d.axisDecomposition r).above k).card - axisShift (p := p) (q := q) -
          (d.block k).content =
      -( ((d.block k).topSize + (d.block k).bottomSize : ℝ)-1)/2 := by
  let size := fun i ↦ ((d.block i).topSize : ℝ) + (d.block i).bottomSize
  have hall : (∑ i, size i) = ((p+q : ℕ) : ℝ) := by
    have e := Fintype.card_congr o.symm
    unfold SplitSlot at e
    simp only [Fintype.card_sigma,Fintype.card_fin] at e
    rw [← e]
    simp [size]
  have hs : (∑ i, if i < k then size i else 0) +
      (∑ i, if k < i then size i else 0) + size k = ((p+q : ℕ) : ℝ) := by
    have he : size k = ∑ i, if i = k then size i else 0 := by simp
    rw [← hall,← sum_add_distrib,he,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy i k with h|h|h
    · simp [h,h.ne,h.ne',h.not_gt]
    · simp [h]
    simp [h,h.ne,h.ne',h.not_gt]
  rw [above_count,leviContent,rhoRadical,axisShift]
  unfold size at hs
  linear_combination hs / 2

end UnitaryBlockDatum

end ClassicalFPP
