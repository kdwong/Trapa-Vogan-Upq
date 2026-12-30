import Upq.FrontOpposition

/-! # The null space on restriction to the second compact factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)
variable {M} (hm : M.Rational)
include hm

theorem F_head (v : M.Bundle) :
    S.F M (M.restrictBundle S.head v) =
    M.restrictBundle S.head (B.H (M.defining.subrank S.old) v) := by
  apply (M.subrank S.head).bundle_ext
  intro i
  rw [F_apply,M.restrictBundle_apply,M.restrictBundle_apply]
  apply opposition_map (hm.defining.subrank S.inj_old) (hm.subrank S.inj_old)
  intro a b u
  change _ = M.component _ (M.defining.E (S.old a) (S.old b) u)
  rw [defining_apply,if_neg (S.ne i a).symm,add_zero]

theorem H_tail (v : M.Bundle) :
    B.H (M.subrank S.old).defining (M.restrictBundle S.old v) =
    M.restrictBundle S.old (B.H (M.defining.subrank S.old) v) := by
  apply opposition_map (hm.defining.subrank S.inj_old) (hm.subrank S.inj_old).defining
  intro a b u
  apply (M.subrank S.old).bundle_ext
  intro i
  rw [defining_apply,restrictBundle_apply,restrictBundle_apply,restrictBundle_apply]
  change _ = M.component _ (M.defining.E (S.old a) (S.old b) u)
  rw [defining_apply]
  simp only [S.inj_old.eq_iff]

theorem H_zero (v : M.Bundle) :
    B.H (M.defining.subrank S.old) v = 0 ↔
    S.F M (M.restrictBundle S.head v) = 0 ∧
    B.H (M.subrank S.old).defining (M.restrictBundle S.old v) = 0 := by
  rw [S.F_head hm,S.H_tail hm]
  constructor
  · intro h
    rw [h,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    apply M.bundle_ext
    intro i
    obtain ⟨j,rfl⟩ := S.e.surjective i
    cases j with
    | inl i => change M.component (S.head i) _ = _; rw [← M.restrictBundle_apply,h₁,map_zero,map_zero]
    | inr j => change M.component (S.old j) _ = _; rw [← M.restrictBundle_apply,h₂,map_zero,map_zero]

end FrontSplit
end Upq.Angular.Order
