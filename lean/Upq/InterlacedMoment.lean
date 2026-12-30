import Upq.InterlacedProduct
import Upq.ColumnSign
import Mathlib.Tactic.Module

/-! # The reduced quadratic polynomial on the direct lowerings -/

noncomputable section
open LinearMap
namespace Upq.Interlacing
variable {E : Type} [AddCommGroup E] [Module ℂ E] (p : Interlacing (Module.End ℂ E))

def moment (r : ℝ) (Y : Module.End ℂ E) : Module.End ℂ E :=
  ((r*(r-1) : ℝ) : ℂ) • 1 - p.X + p.A * Y

def leftPoly (r : ℝ) : Module.End ℂ E :=
  ((r*(r-1) : ℝ) : ℂ) • 1 - (r : ℂ) • p.A - p.C

def rightPoly (r : ℝ) : Module.End ℂ E :=
  ((r*(r-1) : ℝ) : ℂ) • 1 - (r : ℂ) • p.B - p.D

def combined (r : ℝ) : Module.End ℂ E :=
  p.leftPoly r * p.B + p.rightPoly r * p.A + ((2*r-1 : ℝ) : ℂ) • (p.A*p.B)

variable {p} (h : p.Triangular)
include h

theorem Triangular.combination (r : ℝ) :
    p.combined r = ((r*(r-1) : ℝ) : ℂ) • p.S - p.C*p.B - (p.B+p.D)*p.A := by
  rw [combined,leftPoly,rightPoly,S]
  simp only [add_mul,sub_mul,smul_mul_assoc,one_mul,h.AB]
  push_cast
  module

/-- Equation (60), with $S Y=Z$. -/
theorem Triangular.moment (r : ℝ) {Y : Module.End ℂ E} (hy : p.S * Y = p.Z) :
    p.S * Y * p.moment r Y = p.combined r * Y := by
  rw [hy,Interlacing.moment,mul_add,mul_sub,mul_smul_comm,mul_one,h.intertwine,
    ← hy,← mul_assoc,h.coefficient,h.combination]
  rw [hy,add_mul,add_mul,sub_mul,sub_mul,smul_mul_assoc,hy,← mul_assoc]
  abel

end Upq.Interlacing
