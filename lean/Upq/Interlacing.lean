import Mathlib.Tactic.NoncommRing

/-! # Two triangular systems in an arbitrary common order

The projection $Q$ selects the pairs with left index preceding right
index. The relations with $Q$ follow from triangularity in each variable.
-/

namespace Upq

/-- Left and right diagonal blocks $L,R$ of the lower triangular matrix,
the two Casimirs $A,B$, and the projection on the ordered pairs. -/
structure Interlacing (T : Type) where
  L : T
  R : T
  A : T
  B : T
  Q : T

namespace Interlacing
variable {T : Type} [Ring T] (p : Interlacing T)

def S := p.A + p.B
def C := p.L * (p.L + p.A + 1)
def D := p.R * (p.R + p.B + 1)
def U := p.L + (1-p.Q)*p.A
def V := p.R + p.Q*p.B
def J := p.L + p.R + 1

/-- The two entries needed for the direct column of the product. -/
def X := p.L * (p.U+1) + (1-p.Q)*p.A * (p.V+1)
def Y := p.R * (p.V+1) + p.Q*p.B * (p.U+1)
def Z := p.X - p.Y
def shiftedX := p.L * (p.L+1) + p.J * (p.U-p.L)

structure Triangular : Prop where
  LR : p.L * p.R = p.R * p.L
  LB : p.L * p.B = p.B * p.L
  RA : p.R * p.A = p.A * p.R
  AB : p.A * p.B = p.B * p.A
  lowerL : p.Q * p.L * (1-p.Q) = 0
  upperL : (1-p.Q) * (p.L+p.A) * p.Q = 0
  lowerR : (1-p.Q) * p.R * p.Q = 0
  upperR : p.Q * (p.R+p.B) * (1-p.Q) = 0

variable {p} (h : p.Triangular)
include h

theorem Triangular.left : p.U * p.Q = p.Q * p.L := by
  calc
    _ = p.Q*p.L + (1-p.Q)*(p.L+p.A)*p.Q - p.Q*p.L*(1-p.Q) := by
      unfold U
      noncomm_ring
    _ = _ := by rw [h.upperL,h.lowerL,add_zero,sub_zero]

theorem Triangular.right : p.V * (1-p.Q) = (1-p.Q)*p.R := by
  calc
    _ = (1-p.Q)*p.R + p.Q*(p.R+p.B)*(1-p.Q) - (1-p.Q)*p.R*p.Q := by
      unfold V
      noncomm_ring
    _ = _ := by rw [h.upperR,h.lowerR,add_zero,sub_zero]

theorem Triangular.first : p.U * (p.V-p.R) = (p.V-p.R)*p.L := by
  rw [show p.V-p.R = p.Q*p.B by exact add_sub_cancel_left _ _,
    ← mul_assoc,h.left,mul_assoc,h.LB,mul_assoc]

theorem Triangular.second : p.V * (p.U-p.L) = (p.U-p.L)*p.R := by
  rw [show p.U-p.L = (1-p.Q)*p.A by exact add_sub_cancel_left _ _,
    ← mul_assoc,h.right,mul_assoc,h.RA,mul_assoc]

theorem Triangular.comm : p.U * p.V = p.V * p.U := by
  calc
    _ = p.U * (p.V-p.R) + p.U*p.R := by noncomm_ring
    _ = p.V * (p.U-p.L) + p.V*p.L := by
      rw [h.first,h.second,sub_mul,sub_mul,h.LR]
      noncomm_ring
    _ = _ := by noncomm_ring

end Interlacing
end Upq
