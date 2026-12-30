import Upq.HodgeEquiv
import Upq.DualSigned

/-! # Two contractions of the same volume tensor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space (n+1))

def wedgeDual : L.tripleDual.V →ₗ[ℂ] (L.detInv.contragredient.power (n+1)).V :=
  L.contragredient.contragredient.tensorMap (L.detInv.contragredient.power n)
    L.detInv.contragredient.hodge

theorem wedge_entry (x : L.tripleDual.V) (i : Fin (n+1)) (a : Indices n (n+1)) :
    L.detInv.contragredient.entry (Fin.cons i a) (L.wedgeDual x) =
      ∑ k, volume (Fin.cons k a) •
        L.contragredient.component k (L.contragredient.contragredient.component i x) := by
  rw [entry_cons,wedgeDual,tensor_component,hodge_entry]
  rfl

theorem wedge_cup (x : L.Bundle) :
    L.wedgeDual (L.contragredient.cup x) = L.detInv.contragredient.volumeMap x := by
  apply L.detInv.contragredient.entries_ext
  intro a
  rw [← Fin.cons_self_tail a,wedge_entry,volume_entry,cup_apply,
    sum_eq_single (a 0),insert_apply,if_pos rfl]
  · intro j _ hj
    rw [insert_apply,if_neg hj.symm,smul_zero]
  · simp

theorem peel_wedge (x : L.tripleDual.V) :
    L.detInv.contragredient.peel L.detInv L.detInv.cap n (L.wedgeDual x) =
      L.detInv.hodge (L.bendOut x) := by
  apply L.detInv.entries_ext
  intro a
  rw [peel_entry,cap_apply,hodge_entry]
  change (∑ i, L.detInv.component i (L.detInv.contragredient.entry (Fin.cons i a)
    (L.wedgeDual x))) = _
  simp only [L.wedge_entry,map_sum,map_smul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  change _ = volume (Fin.cons k a) • L.component k (L.bendOut x)
  rw [bendOut_apply,Finset.smul_sum]
  rfl

theorem hodge_bend (A : Order (n+1)) (z : ℝ) (x : L.Bundle) :
    L.detInv.contragredient.peel L.detInv L.detInv.cap n
      (A.P (L.detInv.contragredient.power n) z (L.detInv.contragredient.volumeMap x)) =
    L.detInv.hodge (L.bendOut
      (A.P L.contragredient.contragredient z (L.contragredient.cup x))) := by
  rw [← L.wedge_cup,← L.peel_wedge]
  unfold wedgeDual
  rw [tensor_polynomial _ L.co_hodge_equiv]

end Upq.Angular.Space
