import AlgebraicFPP.SpectralReductionProducts

/-! The polynomial traces of the two rows in one block. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

/-- A pair of polynomial traces and the trace of the product through
the opposite row, with its two entries equal. -/
structure Block where
  src : ℝ[X] →ₗ[ℝ] ℝ
  dst : ℝ[X] →ₗ[ℝ] ℝ
  square : ℝ[X] → ℝ

namespace Block

variable (B : Block)

def trace : ℝ[X] →ₗ[ℝ] ℝ := B.src + B.dst

/-- A polynomial selecting the bottom block at a specified point.
The two signs have opposite roles because the invariant form is
negative on the noncompact real directions. -/
def Boundary (s : ℝ) : Prop :=
  ∃ f : ℝ[X], (∀ p, B.src (f*p) = p.eval s * B.src f) ∧
    0 ≤ B.src f * f.eval s ∧ ∀ p : ℝ[X], p.eval s ≠ 0 → 0 < B.square (f*p)

/-- Conditions on a higher block, tested at the same point $s$.
The two divided traces are nonnegative and their sum is less than one. -/
def Above (s : ℝ) : Prop :=
  ∃ (d : ℝ[X]) (u v : ℝ), 0 < d.eval s ∧ 0 ≤ u ∧ 0 ≤ v ∧ u+v < 1 ∧
    ∀ p, d ∣ p →
      B.src p = 0 ∧ B.dst p = 0 ∧ B.square p = 0 ∧
      B.src (divided s p) = u * p.eval s ∧ B.dst (divided s p) = v * p.eval s

def reduction (t : ℝ[X] →ₗ[ℝ] ℝ) : Block :=
  ⟨B.src.comp (reduceBy t),B.dst.comp (reduceBy t),fun p ↦ B.square (reduceBy t p)⟩

theorem reduction_trace (t : ℝ[X] →ₗ[ℝ] ℝ) :
    (B.reduction t).trace = B.trace.comp (reduceBy t) := by
  ext p
  rfl

theorem reduction_add (u v : ℝ[X] →ₗ[ℝ] ℝ) :
    B.reduction (u + v.comp (reduceBy u)) = (B.reduction v).reduction u := by
  unfold reduction
  rw [← reduceBy_reduceBy]
  rfl

end Block

end SpectralPolynomial

end ClassicalFPP
