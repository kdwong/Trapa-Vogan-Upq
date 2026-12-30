import Upq.VolumeTensor
import Upq.PeelProduct
import Upq.DualContraction

/-! # Identifying a dual defining factor with the complementary exterior power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space (n+1))

def hodge : L.Bundle →ₗ[ℂ] (L.power n).V :=
  L.contragredient.peel L L.cap n ∘ₗ L.contragredient.volumeMap

theorem hodge_entry (a : Indices n (n+1)) (x : L.Bundle) :
    L.entry a (L.hodge x) = ∑ k, volume (Fin.cons k a) • L.component k x := by
  rw [hodge,comp_apply,peel_entry,cap_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [column_apply,volume_entry,map_smul]

theorem hodge_signed (x : L.Bundle) : L.Signed (d := n) (-1) (L.hodge x) := by
  intro i j hij
  rw [hodge,comp_apply,← peel_swap,← map_smul,
    L.contragredient.volume_signed x _ _ ((Fin.succ_injective _).ne hij)]

theorem hodge_action (i j : Fin (n+1)) (x : L.Bundle) :
    (L.power n).E i j (L.hodge x) =
      L.hodge (L.contragredient.E i j x + (if i = j then (1:ℂ) else 0) • x) := by
  rw [hodge,comp_apply,peel_equiv _ _ _ L.cap_eqv,volume_action,comp_apply]

theorem hodge_insert (a : Indices n (n+1)) (k : Fin (n+1)) (v : L.V) :
    L.entry a (L.hodge (L.insertAt k v)) = volume (Fin.cons k a) • v := by
  rw [hodge_entry,sum_eq_single k,insert_apply,if_pos rfl]
  · intro i _ hi
    rw [insert_apply,if_neg hi.symm,smul_zero]
  · simp

end Upq.Angular.Space
