import Upq.Interlacing

/-! # Equation (60) without a separation of the two radial orders -/

namespace Upq.Interlacing
variable {T : Type} [Ring T] (p : Interlacing T)

theorem first_entry : p.X = p.U*(p.U+1) - (p.U-p.L)*(p.U-p.V) := by
  have he : (1-p.Q)*p.A = p.U-p.L := (add_sub_cancel_left _ _).symm
  rw [X,he]
  noncomm_ring

theorem second_entry : p.Y = p.V*(p.V+1) + (p.V-p.R)*(p.U-p.V) := by
  have he : p.Q*p.B = p.V-p.R := (add_sub_cancel_left _ _).symm
  rw [Y,he]
  noncomm_ring

variable {p} (h : p.Triangular)
include h

theorem Triangular.factor : p.Z = p.J*(p.U-p.V) := by
  rw [Z,first_entry,second_entry,J]
  calc
    _ = (p.L+p.R+1)*(p.U-p.V) + (p.U*p.V-p.V*p.U) := by noncomm_ring
    _ = _ := by rw [h.comm,sub_self,add_zero]

theorem Triangular.shift :
    p.U*(p.U+1) - (p.U-p.V)*(p.U-p.L) = p.L*(p.L+1) + (p.U-p.L)*p.J := by
  unfold J
  calc
    _ = p.L*(p.L+1) + (p.U-p.L)*(p.L+p.R+1) +
        (p.V*(p.U-p.L) - (p.U-p.L)*p.R) := by noncomm_ring
    _ = _ := by rw [h.second,sub_self,add_zero]

theorem Triangular.intertwine : p.Z*p.X = p.shiftedX*p.Z := by
  have hm : (p.U-p.V)*p.U = p.U*(p.U-p.V) := by rw [sub_mul,mul_sub,h.comm]
  have he : (p.U-p.V)*(p.U*(p.U+1)) = p.U*(p.U+1)*(p.U-p.V) := by
    rw [mul_add p.U p.U,mul_add,← mul_assoc,hm,mul_one,hm,mul_assoc,hm]
    noncomm_ring
  have hl : p.J*(p.L*(p.L+1)) = p.L*(p.L+1)*p.J := by
    have ha : p.J*p.L = p.L*p.J := by
      unfold J
      rw [add_mul,add_mul,h.LR.symm]
      noncomm_ring
    rw [← mul_assoc,ha,mul_assoc,mul_add,mul_one,ha]
    noncomm_ring
  rw [h.factor,p.first_entry,mul_assoc,mul_sub,he,← mul_assoc,← sub_mul,h.shift,
    ← mul_assoc,mul_add,hl,shiftedX]
  noncomm_ring

theorem Triangular.coefficient :
    p.shiftedX*p.S = p.Z*p.A + p.C*p.B + (p.B+p.D)*p.A := by
  have ha : (p.V-p.L)*p.A + (p.U-p.L)*p.B = (p.R-p.L)*p.A + p.A*p.B := by
    unfold V U
    calc
      _ = (p.R-p.L)*p.A + p.A*p.B + p.Q*(p.B*p.A-p.A*p.B) := by noncomm_ring
      _ = _ := by rw [h.AB,sub_self,mul_zero,add_zero]
  have hl : p.L*(p.L+1) + p.J*(p.R-p.L) = p.R*(p.R+1) := by
    unfold J
    rw [mul_sub,add_mul,add_mul,h.LR]
    noncomm_ring
  rw [h.factor,shiftedX,S]
  calc
    _ = p.J*(p.U-p.V)*p.A + p.L*(p.L+1)*p.B + p.L*(p.L+1)*p.A +
        p.J*((p.V-p.L)*p.A+(p.U-p.L)*p.B) := by noncomm_ring
    _ = p.J*(p.U-p.V)*p.A + p.L*(p.L+1)*p.B +
        (p.L*(p.L+1)+p.J*(p.R-p.L))*p.A + p.J*(p.A*p.B) := by rw [ha]; noncomm_ring
    _ = _ := by
      rw [hl,h.AB]
      unfold J C D
      rw [← h.AB]
      calc
        _ = (p.L+p.R+1)*(p.U-p.V)*p.A + (p.L*(p.L+p.A+1))*p.B +
            (p.B+p.R*(p.R+p.B+1))*p.A + (p.R+1)*(p.A*p.B-p.B*p.A) := by noncomm_ring
        _ = _ := by rw [h.AB,sub_self,mul_zero,add_zero]

end Upq.Interlacing
