import Upq.Aq.ThetaEvaluation
import Upq.Aq.SplitOrder

/-! # The split matrix units and the nilradical determinant -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Vogan.Data
open Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 850000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {D : Data p q} {c : Chamber}
  (Q : G.coords.BlockInductionCoordinates D.layout B H)
  {Z : Representations.{0} Q.leviPair}

open Matrix UnitaryBlockDatum
local notation "ι" => Fin (p+q)
local notation "A" => (Q.splitBasis : UnitaryMatrixLie p q)
local notation "B'" => (Q.splitBasis⁻¹ : UnitaryMatrixLie p q)

def splitUnit (i j : ι) := G.coords.lie.symm ((A) * single i j 1 * (B'))

private theorem inverse : (B') * (A) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)

theorem split_unit (i j : ι) :
    splitEntry Q (splitUnit Q i j) = single i j 1 := by
  have h : (B') * (A) = 1 := inverse Q
  rw [splitEntry,splitUnit,G.coords.lie.apply_symm_apply,← mul_assoc,← mul_assoc,h,
    one_mul,mul_assoc,h,mul_one]

theorem unit_entry (i j a b : ι) :
    G.coords.lie (splitUnit Q i j) a b = (A) a i * (B') j b := by
  rw [splitUnit,G.coords.lie.apply_symm_apply,Matrix.mul_apply,sum_eq_single j]
  · rw [mul_single_apply_same,mul_one]
  · exact fun l _ hl ↦ by rw [mul_single_apply_of_ne _ _ _ _ _ hl,zero_mul]
  simp

theorem unit_support (i j a b : ι)
    (h : D.layout.coordinateBlock a ≠ (Q.order i).1 ∨
      D.layout.coordinateBlock b ≠ (Q.order j).1) :
    G.coords.lie (splitUnit Q i j) a b = 0 := by
  rw [unit_entry]
  rcases h with h|h
  · rw [Q.support _ _ h,zero_mul]
  have hi : (B') = (A)ᴴ := by
    rw [← one_mul (B'),← Q.orthonormal,mul_assoc,show (A) * (B') = 1 from mul_eq_one_comm.mp (inverse Q),
      mul_one]
  rw [hi,conjTranspose_apply,Q.support _ _ h,star_zero,mul_zero]

theorem unit_radical {i j : ι} (h : (Q.order j).1 < (Q.order i).1) :
    splitUnit Q i j ∈ Q.radical := by
  rw [Q.radical_entries]
  intro a b hab
  apply unit_support
  by_contra! he
  exact hab (by rwa [he.1,he.2])

theorem unit_borel {i j : ι} (h : (Q.order j).1 = (Q.order i).1)
    (hl : (Q.order i).2.val ≤ (Q.order j).2.val) : splitUnit Q i j ∈ Q.borel := by
  rw [Q.borel_entries,Q.levi_entries]
  constructor
  · intro a b hab
    apply unit_support
    by_contra! he
    exact hab (by rw [he.1,he.2,h])
  intro a b hab
  change splitEntry Q (splitUnit Q i j) a b = 0
  rw [split_unit,single_apply]
  exact if_neg fun he ↦ hl.not_gt (by rwa [he.1,he.2])

theorem unit_trace (h : D.Standard) (i j : ι) (hx : splitUnit Q i j ∈ Q.parabolic) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction ⟨_,hx⟩) =
      if i = j then (D.trace (Q.order i).1 : ℂ) else 0 := by
  rw [Q.radical_trace_entries]
  let M := G.coords.lie (splitUnit Q i j)
  let t : ℂ := D.trace (Q.order i).1
  change D.datum.radicalSum (fun a ↦ M a a) = _
  rw [D.datum.radicalSum_eq h.valid]
  have he : ∑ a, 2 * ((D.datum.rhoRadical (D.datum.coordinateBlock a)) : ℂ) * M a a =
      t * ((B') * (A)) j i := by
    rw [Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [show M a a = _ from unit_entry Q i j a a]
    by_cases ha : D.datum.coordinateBlock a = (Q.order i).1
    · rw [ha,D.radical]
      unfold t
      push_cast
      ring
    rw [Q.support a i ha,zero_mul,mul_zero,mul_zero,mul_zero]
  rw [he,show (B') * (A) = 1 from inverse Q,Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij,t]
  simp [hij,Ne.symm hij]

end Upq.Aq.Vogan.Data
end
