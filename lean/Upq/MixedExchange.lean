import Upq.TraceDual

/-! # Equation (81) on the full inducing space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A) (hl : L.Rational) {w : L.paired.V} (hw : w ∈ L.paired.weight A.γ)

def coupling (L : Space n) (h : ℝ) : Module.End ℂ L.paired.V :=
  (h:ℂ) • 1 - L.tracePair

theorem coupling_apply (L : Space n) (h : ℝ) (x : L.paired.V) :
    coupling L h x = (h:ℂ) • x - L.tracePair x := rfl

include hl hw

theorem mixed_exchange (ha : A.Presents D) (z a : ℝ) :
    A.P L.contragredient z (coupling L (n+a+z-1) (A.QQ L a w)) =
    A.QQ L a (coupling L (n+a+z-1) (A.P L.contragredient z w)) := by
  let t := 1-(n:ℝ)-a
  have he := congrArg L.freeOut (trade_exchange ha hl.contragredient.contragredient
    z t (y := L.freeIn w) (L.freeIn_weight A hw))
  rw [map_sub,map_smul,map_sub,map_smul,L.free_P_out A z,L.free_P_out A z] at he
  conv_rhs at he => rw [L.free_P_in A z w]
  dsimp only [t] at he
  have hr := A.bend_right L (1-n-a) w
  have hl' := A.bend_left L (1-n-a) (A.P L.contragredient z w)
  unfold Space.cross at hr hl'
  rw [bend_inside A L hl hw,hr,
    bend_inside A L hl (A.P_weight hl.contragredient z hw),hl'] at he
  rw [coupling_apply,coupling_apply,map_sub,map_smul,map_sub,map_smul,
    A.trace_QQ hl hw,A.QQ_trace hl (A.P_weight hl.contragredient z hw),
    show ((n+a+z-1 : ℝ):ℂ) = (z:ℂ)-((1-n-a : ℝ):ℂ) by push_cast; ring]
  exact he

end Order
end Upq.Angular
