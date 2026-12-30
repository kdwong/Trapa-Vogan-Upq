import Upq.CarriedPolynomial
import Upq.SignedSwap

/-! # The opposition form with the dual polynomial inserted -/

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
theorem pair_H (A : Order n) (w : (L.carried (d+1)).V) :
    L.frontPair d (A.H (L.carried (d+1)) w) =
    A.H (L.power d).paired (L.frontPair d w) :=
  (opposition_map (hl.contragredient.power _) (hl.power d).contragredient.defining _
    (L.pair_equiv d) _ _).symm

theorem carried_adjoint (ha : A.Presents D) {p q : (L.carried (d+1)).V}
    (hp : p ∈ (L.carried (d+1)).weight A.γ) (hq : q ∈ (L.carried (d+1)).weight A.γ)
    (z : ℝ) :
    ⟪A.H (L.carried (d+1)) (A.carriedQ L (d+1) z p),q⟫_ℂ =
    ⟪p,A.H (L.carried (d+1)) (A.carriedQ L (d+1) z q)⟫_ℂ := by
  rw [← L.pair_inner,← L.pair_inner p,pair_H hl,pair_H hl,pair_Q,pair_Q]
  exact QQ_hermitian (hl.power _) ((L.pairEmbedding d).weight hp) ha
    ((L.pairEmbedding d).weight hq) _

def carriedMetric (A : Order n) (hl : L.Rational) (d : ℕ) (z : ℝ) :
    Module.End ℂ ((L.carried d).weight A.γ) :=
  A.restricted (hl.contragredient.power _) *
    (A.carriedQ L d z).restrict (fun _ hv ↦ A.carried_weight L hl hv z)

theorem carried_psd (ha : A.Presents D) (hp : Opposition.polynomial (dual D) a) :
    (A.carriedMetric hl (d+1) a).IsPositive := by
  refine ⟨fun p q ↦ carried_adjoint hl ha p.property q.property _,fun p ↦ ?_⟩
  change 0 ≤ (⟪A.H (L.carried (d+1)) (A.carriedQ L (d+1) a p.val),p.val⟫_ℂ).re
  rw [← L.pair_inner,pair_H hl,pair_Q]
  exact QQ_sign (hl.power _) ((L.pairEmbedding d).weight p.property) ha hp

end Order
end Upq.Angular
