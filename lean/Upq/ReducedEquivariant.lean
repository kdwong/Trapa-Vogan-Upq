import Upq.ReducedRectangle

/-! # Equivariance of the corrected rectangular map -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)
variable {q : (S.oldDual M).Bundle} {x : M.paired.V}

theorem head_insert (i : Fin g) (p r : Fin n) (v : M.V) :
    (S.oldDual M).E p r (M.insertAt (S.head i) v) =
    M.insertAt (S.head i) ((M.subrank S.old).E p r v) := by
  apply M.bundle_ext
  intro k
  change M.component k (M.contragredient.E (S.old p) (S.old r) _) = _
  rw [contragredient_apply,insert_apply,insert_apply,insert_apply,if_neg (S.ne i p),
    ite_self,sub_zero]
  split <;> simp [subrank]

theorem head_proj (i : Fin g) (p r : Fin n) (v : M.Bundle) :
    (M.subrank S.old).E p r (M.component (S.head i) v) =
    M.component (S.head i) ((S.oldDual M).E p r v) := by
  change _ = M.component _ (M.contragredient.E (S.old p) (S.old r) v)
  rw [contragredient_apply,if_neg (S.ne i r).symm,sub_zero]

variable {M} (hm : M.Rational)
include hm

theorem F_insert (v : M.V) :
    S.F M.contragredient (M.subCup S.head v) =
    M.subCup S.head (B.H (M.subrank S.old) v) := by
  apply (S.headDual M).bundle_ext
  intro i
  exact opposition_map (hm.subrank S.inj_old) (hm.contragredient.subrank S.inj_old)
    (M.insertAt (S.head i)) (S.head_insert M i) B v

theorem F_reduced (q : (S.oldDual M).Bundle) :
    S.F M.contragredient (S.reducedR M q) =
    S.reducedR M (B.H (S.oldDual M).defining q) := by
  rw [reducedR_apply,map_add,reducedR_apply,S.F_insert hm,S.FR hm.contragredient,
    subCap_H S.inj_old hm]

theorem reduced_weight (hq : q ∈ (S.oldDual M).defining.weight B.γ) (i : Fin g) :
    (S.headDual M).component i (S.reducedR M q) ∈ (S.oldDual M).weight B.γ := by
  rw [reducedR_component]
  apply Submodule.add_mem
  · exact map_weight (L := (S.oldDual M).defining) (M := S.oldDual M) _
      (S.contract_equivariant hm.contragredient i) hq
  · exact map_weight (L := M.subrank S.old) (M := S.oldDual M) _ (S.head_insert M i)
      (map_weight (M := M.subrank S.old) _ (subCap_eqv S.inj_old hm) hq)

end FrontSplit
end Upq.Angular.Order
