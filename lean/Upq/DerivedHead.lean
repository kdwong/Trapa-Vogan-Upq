import Upq.ExpandLower
import Upq.CompactKAction

/-! # The split Casimir produces a new highest first-coordinate map -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

namespace HeadMap
variable (F : HeadMap L M b)

theorem K_top (v : L.V) : M.K b (M.insertAt 0 (F.f v)) = 0 := by
  apply M.bundle_ext
  intro i
  rw [K_apply,map_sub,map_smul,Order.casimir_apply,map_zero]
  simp only [insert_apply,apply_ite (M.E _ _),map_zero,sum_ite_eq,mem_univ,if_true]
  induction i using Fin.cases
  · rw [if_pos rfl,F.first,sub_self]
  · simp [F.cross,(Fin.succ_ne_zero _).symm]

theorem cross_into (i : Fin n) (x : L.Bundle) :
    M.defining.E 0 i.succ (F.layer.into x) = M.insertAt 0 (F.f (L.component i x)) := by
  apply M.bundle_ext
  intro k
  rw [M.defining_apply,insert_apply]
  induction k using Fin.cases
  · simp [layer]
  · simp [layer,F.cross]

def derived (hm : M.Rational) : HeadMap L.defining M.defining b where
  f := M.K b ∘ₗ F.layer.into
  old i j x := by
    rw [comp_apply,comp_apply,K_equivariant hm]
    exact congrArg (M.K b) (F.layer.next.old i j x)
  first x := by
    rw [comp_apply,K_equivariant hm,← map_smul]
    exact congrArg (M.K b) (F.layer.next.first x)
  cross i x := by
    rw [comp_apply,K_equivariant hm,F.cross_into,F.K_top]

theorem derived_zero (hm : M.Rational) (x : L.Bundle) :
    M.component 0 ((F.derived hm).f x) = -F.layer.lower x := by
  change M.component 0 (M.K b (F.layer.into x)) = _
  rw [K_apply,map_sub,map_smul,Order.casimir_apply,Fin.sum_univ_succ]
  simp only [LayerMap.into_zero,LayerMap.into_old,smul_zero,map_zero,zero_add,zero_sub,
    LayerMap.lower_apply]

end HeadMap
end Upq.Angular.Space
