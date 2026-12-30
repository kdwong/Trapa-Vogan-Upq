import Upq.HeadMoments
import Upq.EndpointAction
import Upq.WeightForm

/-! # Equation (68) for one initial row -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
variable {x : Row} {k : Fin (n+1)} {R : Rows} (F : L.HeadFace M x.γ)
    (hl : L.Rational) (hm : M.Rational) {p q : L.Bundle}
include hl hm

theorem lift_weight (x : Row) (k : Fin (n+1)) (G : L.HeadFace M x.γ)
    (hp : p ∈ L.defining.weight A.γ) :
    G.lift p ∈ M.defining.weight (A.prepend x k).γ := by
  rw [prepend_γ]
  exact (G.defining hl hm).weight hp

variable (hs : (A.prepend x k).Presents R) (hb : ∀ i, A.γ i ≤ x.γ)
include hs hb

theorem full_moments (hp : p ∈ L.defining.weight A.γ) (hq : q ∈ L.defining.weight A.γ)
    {a c : ℤ} (h : x.u = a ∧ x.v = c ∨ x.u = c ∧ x.v = a) (z : ℝ) (m : ℕ) :
    ⟪(A.prepend x k).H M.defining (((A.prepend x k).P M z ^ m) (F.lift p)),F.lift q⟫_ℂ =
    ⟪(A.frontP x a c 0 M z ^ m) (F.lift p),F.lift (A.H L.defining q)⟫_ℂ := by
  have h₁ := lift_weight hl hm x k F hp
  have h₂ := lift_weight hl hm x k F hq
  have h₃ := Hermitian.powers_mem (fun _ ↦ (A.prepend x k).P_weight hm z) h₁ m
  have hh : (A.prepend x k).H M.defining (F.lift q) = F.lift (A.H L.defining q) :=
    A.head_H x k (F.defining hl hm) hl.defining hm.defining hs hb _ hq
  rw [hermitian hs hm.defining h₃ h₂,hh]
  exact signed_moments (F.defining hl hm) hm hb hp (A.H_weight hl.defining hq) h k z m

theorem endpoint_moments (ha : A.Presents D) (hp : p ∈ L.defining.weight A.γ)
    (hq : q ∈ L.defining.weight A.γ) {a : ℤ}
    (he : x.u = a ∧ x.v = x.γ-a ∨ x.u = x.γ-a ∧ x.v = a) (m : ℕ) :
    ⟪(A.prepend x k).H M.defining (((A.prepend x k).P M a ^ (m+1)) (F.lift p)),F.lift q⟫_ℂ =
    ⟪A.H L.defining (A.P L (a+1) ((A.increment L x.γ a ^ m) (L.K x.γ p))),L.K x.γ q⟫_ℂ := by
  have hw := Hermitian.powers_mem (fun _ ↦ increment_weight hl x.γ a (A := A))
    (Space.K_weight hl hp x.γ) m
  rw [full_moments F hl hm hs hb hp hq he,A.endpoint_powers x F hm hl hp,
    F.lift_apply,F.pair_inner hm,map_zero,inner_zero_left,zero_add,inner_neg_left,
    inner_neg_right,neg_neg,hermitian ha hl.defining (A.P_weight hl _ hw)
      (Space.K_weight hl hq x.γ),Space.K_opposition hl]

end Order
end Upq.Angular
