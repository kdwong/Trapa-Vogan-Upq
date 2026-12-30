import Upq.TraceDual
import Upq.CompactK
import Upq.PolynomialDifference

/-! # Contraction of the quadratic coefficient with the dual position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

def traceK (b : ℤ) : L.paired.V →ₗ[ℂ] L.V :=
  ∑ i, L.component i ∘ₗ L.K b ∘ₗ L.defining.component i ∘ₗ L.trade

theorem traceK_apply (b : ℤ) (w : L.paired.V) :
    L.traceK b w = ∑ i, L.component i (L.K b (L.defining.component i (L.trade w))) := by
  rw [traceK,LinearMap.sum_apply]
  rfl

theorem K_trace_component (b : ℤ) (w : L.paired.V) (i : Fin n) :
    L.component i (L.K b (L.defining.component i (L.trade w))) =
    (b:ℂ) • L.component i (L.contragredient.component i w) -
      (L.component i (L.contragredient.component i (Order.omegaF L.contragredient w)) +
        L.cap w) := by
  rw [K_apply,map_sub,map_smul,trade_apply,Order.casimir_apply,Order.casimir_apply,
    map_sum,cap_apply,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [contragredient_apply,if_pos rfl,sub_add_cancel,trade_apply]

theorem traceK_formula (b : ℤ) (w : L.paired.V) :
    L.traceK b w = ((b:ℂ)-n) • L.cap w - L.cap (Order.omegaF L.contragredient w) := by
  rw [traceK_apply]
  simp only [L.K_trace_component b w,sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,
    sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,← L.cap_apply]
  module

theorem cap_slope (b c : ℤ) (w : L.paired.V) :
    L.cap (L.contragredient.slope ((b:ℝ)-c+1-n) w) =
    L.traceK b w - (c:ℂ) • L.cap w := by
  rw [slope_apply,map_sub,map_smul,traceK_formula]
  push_cast
  module

end Space
end Upq.Angular
