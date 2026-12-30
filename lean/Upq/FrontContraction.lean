import Upq.FrontRestriction

/-! # The two rectangular parts of the tensor Casimir in Lemma 17.1 -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)

def contractAt (i : Fin g) : (M.subrank S.old).Bundle →ₗ[ℂ] M.V :=
  ∑ j, M.E (S.old j) (S.head i) ∘ₗ (M.subrank S.old).component j

def expandAt (i : Fin g) : M.V →ₗ[ℂ] (M.subrank S.old).Bundle :=
  (M.subrank S.old).assemble fun j ↦ M.E (S.head i) (S.old j)

theorem contractAt_apply (i : Fin g) (q : (M.subrank S.old).Bundle) :
    S.contractAt M i q =
      ∑ j, M.E (S.old j) (S.head i) ((M.subrank S.old).component j q) := by
  simp only [contractAt,LinearMap.sum_apply,comp_apply]

theorem expandAt_apply (i : Fin g) (p : M.V) (j : Fin n) :
    (M.subrank S.old).component j (S.expandAt M i p) = M.E (S.head i) (S.old j) p := rfl

variable {M} (hm : M.Rational)
include hm

theorem pair_at (i) (p : M.V) (q : (M.subrank S.old).Bundle) :
    ⟪S.contractAt M i q,p⟫_ℂ = ⟪q,S.expandAt M i p⟫_ℂ := by
  rw [contractAt_apply,sum_inner,(M.subrank S.old).bundle_inner]
  exact sum_congr rfl fun j _ ↦ hm.hermitian _ _ _ _

theorem expand_equivariant (i) (a b : Fin n) (v : M.V) :
    (M.subrank S.old).defining.E a b (S.expandAt M i v) =
    S.expandAt M i ((M.subrank S.old).E a b v) := by
  apply (M.subrank S.old).bundle_ext
  intro j
  rw [defining_apply,expandAt_apply,expandAt_apply,expandAt_apply]
  have h := hm.bracket (S.old a) (S.old b) (S.head i) (S.old j) v
  simp only [(S.ne i b).symm,if_false,S.inj_old.eq_iff,zero_sub] at h
  exact add_eq_of_eq_sub ((sub_eq_iff_eq_add.mp h).trans (by rw [sub_eq_add_neg,add_comm (-_)]))

theorem contract_equivariant (i) (a b : Fin n) (v : (M.subrank S.old).Bundle) :
    (M.subrank S.old).E a b (S.contractAt M i v) =
    S.contractAt M i ((M.subrank S.old).defining.E a b v) := by
  apply ext_inner_right ℂ
  intro w
  rw [(hm.subrank S.inj_old).hermitian,S.pair_at hm,S.pair_at hm,
    (hm.subrank S.inj_old).defining.hermitian,S.expand_equivariant hm]

end FrontSplit
end Upq.Angular.Order
