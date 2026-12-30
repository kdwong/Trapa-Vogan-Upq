import Upq.ElementaryColumn
import Upq.LowerPower

/-! # The commuting lowering operators on elementary tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

def lowerWord (M : Space (n+1)) (a : Indices d n) :=
  (List.ofFn fun k ↦ M.E (a k).succ 0).prod

variable (hm : M.Rational)
include hm

theorem lower_commute (i j : Fin n) : Commute (M.E i.succ 0) (M.E j.succ 0) := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  rw [Module.End.mul_apply,Module.End.mul_apply,hm.bracket,
    if_neg (Fin.succ_ne_zero j).symm,if_neg (Fin.succ_ne_zero i),sub_zero]

omit hm in
theorem lower_cons (i : Fin n) (a : Indices d n) :
    M.lowerWord (Fin.cons i a) = M.E i.succ 0 * M.lowerWord a := by
  simp only [lowerWord,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.prod_cons]

theorem lower_order (i : Fin n) (a : Indices d n) :
    M.E i.succ 0 * M.lowerWord a = M.lowerWord a * M.E i.succ 0 := by
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hy
  exact lower_commute hm _ _

theorem LayerMap.φ_elementary (F : LayerMap L M b) (a : Indices d n) (v : L.V) :
    F.φ hm d (L.elementary a v) = M.lowerWord a (F.f v) := by
  induction d generalizing L b with
  | zero => rw [lowerWord,List.ofFn_zero,List.prod_nil]; rfl
  | succ d ih =>
    have e (i : Fin n) : (F.lowered hm).f (L.insertAt i v) = M.E i.succ 0 (F.f v) := by
      simp only [lowered,lower_apply,L.insert_apply,apply_ite F.f,apply_ite (M.E _ _),map_zero,
        sum_ite_eq,mem_univ,if_true]
    rw [← Fin.cons_self_tail a,φ_next,rebase_elementary,ih,e,lower_cons,lower_order hm,
      Module.End.mul_apply]

end Upq.Angular.Space
