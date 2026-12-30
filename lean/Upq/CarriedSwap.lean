import Upq.CarriedMetric
import Upq.LinkApart

/-! # Evaluation in an arbitrary defining position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
open Hermitian.Fusion
variable (hl : L.Rational) (i : Fin (d+1))

include hl in
theorem carried_swap (ha : A.Presents D) (a : ℤ) (i j : Fin (d+1)) :
    (A.carriedMetric hl (d+1) a * L.contragredient.signedSwap A.γ 1 i j).IsSymmetric := by
  intro p q
  change ⟪A.H _ (A.carriedQ L (d+1) a (((1:ℝ):ℂ) • L.contragredient.shuffle (swap i j) p.val)),q.val⟫_ℂ =
    ⟪p.val,A.H _ (A.carriedQ L (d+1) a (((1:ℝ):ℂ) • L.contragredient.shuffle (swap i j) q.val))⟫_ℂ
  rw [Complex.ofReal_one,one_smul,one_smul,← permute_Q,shuffle_H hl.contragredient,
    Space.shuffle_adjoint,swap_inv,carried_adjoint hl ha p.property
      (L.contragredient.shuffle_weight _ q.property)]

def atPair (L : Space n) (i : Fin (d+1)) :
    (L.carried (d+1)).V →ₗ[ℂ] (L.power d).paired.V :=
  L.frontPair d ∘ₗ L.contragredient.shuffle (swap 0 i)

theorem atPair_inner (p q : (L.carried (d+1)).V) :
    ⟪atPair L i p,atPair L i q⟫_ℂ = ⟪p,q⟫_ℂ := by
  rw [atPair,comp_apply,comp_apply,pair_inner,shuffle_inner]

theorem atPair_weight {p : (L.carried (d+1)).V} (hp : p ∈ (L.carried (d+1)).weight γ) :
    atPair L i p ∈ (L.power d).paired.weight γ :=
  (L.pairEmbedding d).weight (L.contragredient.shuffle_weight _ hp)

theorem atPair_P (A : Order n) (p : (L.carried (d+1)).V) (z : ℝ) :
    atPair L i (A.position L.contragredient i z p) =
      A.P (L.power d).contragredient z (atPair L i p) := by
  rw [atPair,comp_apply,comp_apply,position_shuffle,swap_apply_right,position_first,
    frontPair,tensor_polynomial _ (L.outer_equiv d)]

end Order
end Upq.Angular
