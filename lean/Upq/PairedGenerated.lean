import Upq.MixedExchange
import Upq.PairedMetric

/-! # Stability of the generated space under the paired operators -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (hl : L.Rational) {y : L.paired.V}
include hl

theorem Generated.QQ (hw : A.Generated L.paired y) (a : ℝ) :
    A.Generated L.paired (A.QQ L a y) := by
  rw [QQ_apply]
  exact .natural hl.defining.contragredient hl.contragredient.defining _ L.trade_back
    (.dual hl.defining (.natural hl.contragredient.defining hl.defining.contragredient
      _ L.trade_equiv hw) _)

omit hl in
theorem trace_eqv (p q : Fin n) (x : L.paired.V) :
    L.paired.E p q (L.tracePair x) = L.tracePair (L.paired.E p q x) := by
  rw [Space.tracePair,comp_apply,comp_apply,cup_eqv,cap_eqv]

omit hl in
theorem coupling_eqv (h : ℝ) (p q : Fin n) (x : L.paired.V) :
    L.paired.E p q (coupling L h x) = coupling L h (L.paired.E p q x) := by
  rw [coupling_apply,coupling_apply,map_sub,map_smul,trace_eqv]

theorem Generated.couple (hw : A.Generated L.paired y) (h : ℝ) :
    A.Generated L.paired (coupling L h y) :=
  .natural hl.contragredient.defining hl.contragredient.defining _ (coupling_eqv (L := L) h) hw

omit hl in
theorem coupling_weight (hw : y ∈ L.paired.weight A.γ) (h : ℝ) :
    coupling L h y ∈ L.paired.weight A.γ := map_weight _ (coupling_eqv (L := L) _) hw

theorem coupling_H (A : Order n) (h : ℝ) (x : L.paired.V) :
    A.H L.paired (coupling L h x) = coupling L h (A.H L.paired x) :=
  opposition_map hl.contragredient.defining hl.contragredient.defining _ (coupling_eqv (L := L) h) A x

omit hl in
theorem coupling_inner (L : Space n) (h : ℝ) (x y : L.paired.V) :
    ⟪coupling L h x,y⟫_ℂ = ⟪x,coupling L h y⟫_ℂ := by
  rw [coupling_apply,coupling_apply,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Space.tracePair,comp_apply,comp_apply,cup_inner,
    ← inner_conj_symm x (L.cup (L.cap y)),cup_inner,inner_conj_symm]

end Order
end Upq.Angular
