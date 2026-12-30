import Upq.CompactPieri
import Upq.TensorColumn
import Upq.MultiplicityTrace

/-! # The one-box summands under tensor adjunction -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L U : Space n}
  (e : L.Embedding U.contragredient)

/-- The map from F ⊗ L to U adjoint to a map from L to F* ⊗ U. -/
def contract := L.combine fun i ↦ U.component i ∘ₗ e.f

theorem contract_insert (i : Fin n) (v : L.V) :
    contract e (L.insertAt i v) = U.component i (e.f v) :=
  L.combine_insert _ i v

theorem contract_equiv (a b : Fin n) (x : L.Bundle) :
    U.E a b (contract e x) = contract e (L.defining.E a b x) := by
  rw [← L.decompose x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg (U.component i) (e.equiv a b (L.component i x))
  rw [U.contragredient_apply] at he
  rw [L.insert_action,map_add,contract_insert,contract_insert,sub_eq_iff_eq_add.mp he]
  split
  · exact congrArg (_ + ·) (contract_insert e _ _).symm
  · rw [map_zero]

theorem contract_dual (hl : L.Rational) (hu : U.Rational) (a b : Fin n) (x : U.V) :
    L.defining.E a b (adjoint (contract e) x) = adjoint (contract e) (U.E a b x) :=
  hl.defining.adjoint_equiv hu (contract_equiv e) a b x

theorem contract_highest (hl : L.Rational) (hu : U.Rational) {γ : Weight n}
    {x : U.V} (hx : x ∈ U.weight γ) (hk : ∀ i j, i < j → U.E i j x = 0) :
    adjoint (contract e) x ∈ L.defining.weight γ ∧
    ∀ i j, i < j → L.defining.E i j (adjoint (contract e) x) = 0 := by
  constructor
  · intro i
    rw [contract_dual e hl hu,hx,map_smul]
  · intro i j hij
    rw [contract_dual e hl hu,hk i j hij,map_zero]

end Upq.Angular.Space
