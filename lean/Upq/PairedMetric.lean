import Upq.PairedDual

/-! # The metric on the paired auxiliary positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (hl : L.Rational) {w y : L.paired.V} (hw : w ∈ L.paired.weight A.γ)
include hl hw

theorem QQ_weight (z : ℝ) : A.QQ L z w ∈ L.paired.weight A.γ :=
  map_weight (L := L.defining.contragredient) (M := L.paired) L.trade L.trade_back (A.Q_weight hl.defining (map_weight _ L.trade_equiv hw) z)

omit hw in
theorem QQ_H (A : Order n) (w : L.paired.V) (z : ℝ) :
    A.H L.paired (A.QQ L z w) =
    L.trade (A.H L.defining.contragredient (A.Q L.defining z (L.trade w))) :=
  opposition_map hl.defining.contragredient hl.contragredient.defining _ L.trade_back _ _

theorem QQ_hermitian (ha : A.Presents D) (hy : y ∈ L.paired.weight A.γ) (z : ℝ) :
    ⟪A.H L.paired (A.QQ L z w),y⟫_ℂ = ⟪w,A.H L.paired (A.QQ L z y)⟫_ℂ := by
  have he := Q_hermitian ha hl.defining (map_weight _ L.trade_equiv hw)
    (map_weight _ L.trade_equiv hy) z
  rw [← L.trade_inner (A.H L.paired _) y,← L.trade_inner w,
    QQ_H hl A w,QQ_H hl A y,trade_twice,trade_twice]
  exact he

theorem QQ_sign (ha : A.Presents D) {a : ℤ} (hp : Opposition.polynomial (dual D) a) :
    0 ≤ (⟪A.H L.paired (A.QQ L a w),w⟫_ℂ).re := by
  rw [← L.trade_inner,QQ_H hl A w,trade_twice]
  exact Q_sign ha hl.defining hp (map_weight _ L.trade_equiv hw)

theorem QQ_radical (ha : A.Presents D) (he : A.H L.paired w = 0) (z : ℝ) :
    A.H L.paired (A.QQ L z w) = 0 := by
  rw [QQ_H hl A w,Q_radical ha hl.defining (map_weight _ L.trade_equiv hw)
    (by rw [opposition_map hl.contragredient.defining hl.defining.contragredient _ L.trade_equiv,
      he,map_zero]),map_zero]

end Order
end Upq.Angular
