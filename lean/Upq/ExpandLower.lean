import Upq.Rebase

/-! # Moving a lowering past the remaining old tensor factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

def contractOld (M : Space (n+1)) : M.Bundle →ₗ[ℂ] M.V :=
  ∑ j : Fin n, M.E j.succ 0 ∘ₗ M.component j.succ

theorem contractOld_apply (x : M.Bundle) :
    M.contractOld x = ∑ j : Fin n, M.E j.succ 0 (M.component j.succ x) := by
  simp only [contractOld,LinearMap.sum_apply,comp_apply]

namespace LayerMap
variable (F : LayerMap L M b)

theorem expand_lower (hm : M.Rational) (x : (L.power (d+1)).V) :
    (F.expand d).lower x =
      ((F.lowered hm).expand d).f (L.rebase d x) := by
  rw [← F.expand_peel (F.lowered hm) M.contractOld
    (fun y ↦ by simp only [contractOld_apply,into_old,lowered,lower_apply])]
  apply M.entries_ext
  intro a
  rw [lower_apply,map_sum,peel_entry,contractOld_apply]
  apply sum_congr rfl
  intro i _
  rw [column_apply,entry_cons,expand_next,into_old,entry_unit]
  suffices ∑ k, (if i.succ = a k then M.entry (Function.update a k 0)
      ((F.expand d).f ((L.power d).component i x)) else 0) = 0 by rw [this,add_zero]
  apply sum_eq_zero
  intro k _
  rw [F.expand_zero _ _ k (Function.update_self _ _ _),ite_self]

end LayerMap
end Upq.Angular.Space
