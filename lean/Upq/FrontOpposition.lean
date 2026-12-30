import Upq.FrontContraction

/-! # The old opposition form and the two rectangular maps -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)

def R : (M.subrank S.old).Bundle →ₗ[ℂ] (M.subrank S.head).Bundle :=
  (M.subrank S.head).assemble (S.contractAt M)

def T : (M.subrank S.head).Bundle →ₗ[ℂ] (M.subrank S.old).Bundle :=
  ∑ i, S.expandAt M i ∘ₗ (M.subrank S.head).component i

def F : Module.End ℂ (M.subrank S.head).Bundle :=
  (M.subrank S.head).assemble fun i ↦ B.H (M.subrank S.old) ∘ₗ (M.subrank S.head).component i

theorem R_apply (q : (M.subrank S.old).Bundle) (i) :
    (M.subrank S.head).component i (S.R M q) = S.contractAt M i q := rfl

theorem T_apply (p : (M.subrank S.head).Bundle) :
    S.T M p = ∑ i, S.expandAt M i ((M.subrank S.head).component i p) := by
  simp only [T,LinearMap.sum_apply,comp_apply]

theorem F_apply (p : (M.subrank S.head).Bundle) (i) :
    (M.subrank S.head).component i (S.F M p) =
    B.H (M.subrank S.old) ((M.subrank S.head).component i p) := rfl

variable {M} (hm : M.Rational)
include hm

theorem RT (p : (M.subrank S.head).Bundle) (q : (M.subrank S.old).Bundle) :
    ⟪S.R M q,p⟫_ℂ = ⟪q,S.T M p⟫_ℂ := by
  rw [(M.subrank S.head).bundle_inner,T_apply,inner_sum]
  exact sum_congr rfl fun i _ ↦ S.pair_at hm _ _ _

theorem HT (p : (M.subrank S.head).Bundle) :
    B.H (M.subrank S.old).defining (S.T M p) = S.T M (S.F M p) := by
  rw [T_apply,map_sum,T_apply]
  apply sum_congr rfl
  intro i _
  exact opposition_map (hm.subrank S.inj_old) (hm.subrank S.inj_old).defining
    (S.expandAt M i) (S.expand_equivariant hm i) B _

theorem FR (q : (M.subrank S.old).Bundle) :
    S.F M (S.R M q) = S.R M (B.H (M.subrank S.old).defining q) := by
  apply (M.subrank S.head).bundle_ext
  intro i
  exact opposition_map (hm.subrank S.inj_old).defining (hm.subrank S.inj_old)
    (S.contractAt M i) (S.contract_equivariant hm i) B _

end FrontSplit
end Upq.Angular.Order
