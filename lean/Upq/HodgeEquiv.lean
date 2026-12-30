import Upq.HodgeMap
import Upq.Determinant

/-! # Canceling the determinant character of the volume form -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space (n+1))
variable (i j : Fin (n+1))

abbrev detInv := L.twist (-1)

theorem det_inv_action (x : L.V) :
    L.detInv.E i j x + (if i = j then (1:ℂ) else 0) • x = L.E i j x := by
  unfold detInv
  rw [twist_apply,add_assoc,← add_smul]
  split <;> simp

theorem co_det_inv_action (x : L.Bundle) :
    L.detInv.contragredient.E i j x + (if i = j then (1:ℂ) else 0) • x =
    L.contragredient.E i j x := by
  apply L.bundle_ext
  intro k
  rw [map_add,map_smul,L.contragredient_apply]
  change L.detInv.component k (L.detInv.contragredient.E i j x) + _ = _
  rw [contragredient_apply,sub_add_eq_add_sub]
  exact congrArg (fun v ↦ v - (if j = k then L.component i x else 0)) (L.det_inv_action i j _)

theorem volume_equiv (x : L.Bundle) :
    (L.detInv.contragredient.power (n+1)).E i j (L.detInv.contragredient.volumeMap x) =
      L.detInv.contragredient.volumeMap (L.contragredient.E i j x) := by
  rw [volume_action,L.co_det_inv_action]

theorem hodge_equiv (x : L.Bundle) :
    (L.detInv.power n).E i j (L.detInv.hodge x) =
      L.detInv.hodge (L.contragredient.E i j x) := by
  rw [hodge_action,L.co_det_inv_action]

theorem co_hodge_equiv (x : L.contragredient.Bundle) :
    (L.detInv.contragredient.power n).E i j (L.detInv.contragredient.hodge x) =
      L.detInv.contragredient.hodge (L.contragredient.contragredient.E i j x) := by
  rw [hodge_action]
  congr 1
  apply L.contragredient.bundle_ext
  intro k
  rw [map_add,map_smul,L.contragredient.contragredient_apply]
  change L.detInv.contragredient.component k
    (L.detInv.contragredient.contragredient.E i j x) + _ = _
  rw [contragredient_apply,sub_add_eq_add_sub]
  exact congrArg (fun v ↦ v - (if j = k then L.contragredient.component i x else 0))
    (L.co_det_inv_action i j _)

end Upq.Angular.Space
