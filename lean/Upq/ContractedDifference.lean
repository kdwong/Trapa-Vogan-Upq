import Upq.TraceColumn
import Upq.CarriedSwap

/-! # Polarization after contraction of the dual position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
variable (hl : L.Rational)
include hl

theorem cap_QQ (A : Order n) {w : L.paired.V} (hw : w ∈ L.paired.weight A.γ) (a : ℝ) :
    L.cap (A.QQ L a w) = L.cap (A.P L.contragredient (1-n-a) w) := by
  rw [← A.bend_inside L hl hw]
  change L.cap (L.freeOut (L.cross
    (A.P L.tripleDual (1-n-a) (L.cross (L.freeIn w))))) = _
  rw [cap_cross,capFirst_P,cap_cross_in]

theorem cap_difference {w : L.paired.V} (hw : w ∈ L.paired.weight A.γ) (a b c : ℤ) :
    L.cap (A.P L.contragredient (b-c+a) w) =
    (((n:ℤ)+b-c+2*a-1:ℤ):ℂ) • (L.traceK b w - (c:ℂ) • L.cap w) +
      L.cap (A.QQ L a w) := by
  have e := congrArg L.cap (A.difference (L := L.contragredient) hw (b-c+a) (1-n-a))
  have e₁ : (b:ℝ)-c+a+(1-n-a) = (b:ℝ)-c+1-n := by ring
  have e₂ : (b:ℝ)-c+a-(1-n-a) = ↑((n:ℤ)+b-c+2*a-1:ℤ) := by push_cast; ring
  rw [map_sub,map_smul,e₁,e₂,Complex.ofReal_intCast,L.cap_slope] at e
  rw [cap_QQ hl A hw]
  exact sub_eq_iff_eq_add.mp e

end Order
end Upq.Angular
