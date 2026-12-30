import AlgebraicFPP.UnitaryBalancedBrackets
import AlgebraicFPP.UnitaryPairedGram

/-! Evaluation of the angular character on the compact summands. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (o : Fin (p+q) ≃ d.SplitSlot)
  (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p+q)
local notation "G" => d.splitGram o
local notation "a₀" => paired d o k
local notation "M" => UnitaryMatrixLie p q

theorem vector_off (s : ℂ) (i : Fin (r)) (x : I) (hx : (o x).1 ≠ k) :
    (a₀).vector s i x = 0 := by
  have h : x ≠ (a₀).first i := by
    intro e
    apply hx
    rw [e,order_first]
  have e : x ≠ (a₀).last i := by
    intro e'
    apply hx
    rw [e',order_last]
  simp only [PairedAxes.vector,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne h,
    Pi.single_eq_of_ne e,smul_zero,add_zero]

theorem unit_off (s t : ℂ) (i j : Fin (r)) (x y : I)
    (h : (o x).1 ≠ k ∨ (o y).1 ≠ k) :
    (a₀).unit s t i j x y = 0 := by
  simp only [PairedAxes.unit,Matrix.smul_apply,vecMulVec_apply]
  rcases h with hx|hy
  · rw [vector_off d o k _ _ _ hx,zero_mul,smul_zero]
  rw [vector_off d o k _ _ _ hy,mul_zero,smul_zero]

/-- The angular character with one specified orientation offset per
block, written in the chosen split coordinates. -/
def angular (z : Fin d.length → ℂ) (X : M) : ℂ :=
  ∑ i, ((d.leviContent (o i).1 : ℂ) * X i i + z (o i).1 * ((G) * X) i i)

theorem angular_unit (z : Fin d.length → ℂ) {s : ℂ} (hs : s*s = 1) (i j : Fin (r)) :
    angular d o z ((a₀).unit s s i j) =
      if i = j then (d.leviContent k : ℂ) + z k * s else 0 := by
  let X := (a₀).unit s s i j
  have he : angular d o z X = ((d.leviContent k : ℂ) + z k * s) * X.trace := by
    rw [angular,show (G) * X = s • X from (gram_unit d o k hs hs i j).1,
      Matrix.trace,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.diag_apply]
    by_cases h : (o x).1 = k
    · rw [h]; ring
    rw [show X x x = 0 from unit_off d o k s s i j x x (.inl h)]
    simp
  rw [he,show X.trace = _ from (a₀).diagonal_trace hs i j]
  split <;> simp

theorem angular_off (x : M) (h : ∀ i j, (o j).1 = k → x i j = 0)
    (u v : Fin d.length → ℂ) (he : ∀ i, i ≠ k → u i = v i) :
    angular d o u x = angular d o v x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (o i).1 = k
  · have hz : ((G) * x) i i = 0 := by simp [Matrix.mul_apply,h _ _ hi]
    rw [hz,mul_zero,mul_zero]
  rw [he _ hi]

end UnitaryDeterminant

end ClassicalFPP
