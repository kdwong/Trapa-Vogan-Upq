import AlgebraicFPP.BalancedRowBlock
import ClassicalFPP.SectionThreeUnitaryRows

/-! Row offsets for rectangles, parallelograms and either trapezoid. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
open SpectralPolynomial UnitaryRows
namespace UnitaryBlock

variable (B : UnitaryBlock)

/-- The final axis of a longer row has exponent zero. -/
def padded (i : ℕ) : ℝ :=
  if h : i < min B.topSize B.bottomSize then B.exponent ⟨i,h⟩ else 0

theorem padded_pair (i : Fin (min B.topSize B.bottomSize)) :
    B.padded i = B.exponent i := by simp [padded,i.isLt]

theorem padded_nonneg (h : B.IsValid) (i : ℕ) : 0 ≤ B.padded i := by
  unfold padded
  split
  · exact h.2.2.2 _
  exact le_rfl

theorem padded_last (r : Bool) :
    B.padded (min (blockRowSize (!r) B) (blockRowSize r B)) = 0 := by
  cases r <;> simp [blockRowSize,padded,min_comm]

/-- The row $r$ is raised and its complement is lowered. -/
def rowOffset (r : Bool) : ℝ :=
  1/2 - blockRowImbalance r B + blockRowOrientation r B

theorem rowOffset_neg (r : Bool) : B.rowOffset (!r) = 1 - B.rowOffset r := by
  cases r <;> simp [rowOffset,blockRowImbalance,blockRowOrientation,blockRowSize] <;> ring

theorem rowOffset_range (h : B.IsValid) (r : Bool) :
    0 ≤ B.rowOffset r ∧ B.rowOffset r ≤ 1 := by
  have he (s : Bool) : B.rowOffset s ≤ 1 := by
    unfold rowOffset
    linarith [(blockRowImbalance_endpoints B h s).2]
  have hl := he (!r)
  rw [rowOffset_neg] at hl
  exact ⟨by linarith,he r⟩

theorem rowOffset_size (h : B.IsValid) (r : Bool)
    (hs : blockRowSize r B < blockRowSize (!r) B) :
    blockRowSize (!r) B = blockRowSize r B + 1 ∧ B.rowOffset r = 0 := by
  have hh := h.2.1
  have he : B.shape = .trapezoid ∧ blockRowSize (!r) B = blockRowSize r B + 1 := by
    cases e : B.shape <;> cases r <;> simp [e,blockRowSize] at hh hs ⊢ <;> omega
  refine ⟨he.2,?_⟩
  rw [rowOffset,blockRowImbalance,he.2]
  have ho : blockRowOrientation r B = 0 := by
    simp [blockRowOrientation,orientationOffset,he.1]
  rw [ho,Nat.cast_add,Nat.cast_one]
  ring

theorem rowOffset_fits (h : B.IsValid) {r : Bool} (hf : UnitaryBlockDatum.Fits B r) :
    B.topSize = B.bottomSize ∧ B.rowOffset r ≤ 1/2 := by
  have hh := h.2.1
  cases r <;> rcases hf with hf|hf <;> rw [hf] at hh <;>
    change B.topSize = B.bottomSize at hh <;>
    exact ⟨hh,by norm_num [rowOffset,blockRowImbalance,blockRowSize,blockRowOrientation,
      hh,orientationOffset,hf]⟩

def spectralRow (r : Bool) : Fin (blockRowSize r B) → ℝ := fun i ↦ B.padded i

def spectralBlock (r : Bool) : Block :=
  (BalancedTrace.rowBlock (B.spectralRow (!r)) (B.spectralRow r)
    (B.rowOffset r)).translate B.content

end UnitaryBlock

end ClassicalFPP
