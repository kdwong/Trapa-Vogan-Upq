import Upq.FreePosition

/-! # Moving the free position past both dual positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

theorem cotensor_equiv (f : L.V →ₗ[ℂ] M.V)
    (hf : ∀ i j v, M.E i j (f v) = f (L.E i j v)) (i j : Fin n) (v : L.Bundle) :
    M.contragredient.E i j (L.tensorMap M f v) =
      L.tensorMap M f (L.contragredient.E i j v) := by
  apply M.bundle_ext
  intro a
  rw [M.contragredient_apply,tensor_component,tensor_component,hf,tensor_component,
    L.contragredient_apply,map_sub,apply_ite f,map_zero]

def rotateFree : L.tripleDual.V →ₗ[ℂ] L.defining.contragredient.contragredient.V :=
  L.paired.tensorMap L.defining.contragredient L.trade ∘ₗ L.contragredient.trade

theorem rotateFree_eqv (p q : Fin n) (y : L.tripleDual.V) :
    L.defining.contragredient.contragredient.E p q (L.rotateFree y) =
    L.rotateFree (L.tripleDual.E p q y) := by
  rw [rotateFree,comp_apply,comp_apply,cotensor_equiv (M := L.defining.contragredient) L.paired L.trade L.trade_equiv,
    L.contragredient.trade_equiv]

def freeMap : L.four.V →ₗ[ℂ] L.defining.tripleDual.V :=
  L.tripleDual.tensorMap L.defining.contragredient.contragredient L.rotateFree

theorem freeMap_P (A : Order n) (z : ℝ) (y : L.four.V) :
    L.freeMap (A.P L.tripleDual z y) =
    A.P L.defining.contragredient.contragredient z (L.freeMap y) :=
  (tensor_polynomial _ L.rotateFree_eqv _ _ _).symm

end Space
end Upq.Angular
