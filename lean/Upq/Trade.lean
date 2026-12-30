import Upq.DualMetric

/-! # Interchanging the positions of a defining and a dual factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

def trade : L.contragredient.Bundle →ₗ[ℂ] L.defining.Bundle :=
  L.defining.assemble fun i ↦ L.assemble fun j ↦ L.component i ∘ₗ L.contragredient.component j

theorem trade_apply (x : L.contragredient.Bundle) (i j : Fin n) :
    L.component j (L.defining.component i (L.trade x)) =
    L.component i (L.contragredient.component j x) := rfl

theorem trade_twice (x : L.contragredient.Bundle) : L.trade (L.trade x) = x := by
  apply L.contragredient.bundle_ext
  intro i
  apply L.bundle_ext
  intro j
  rfl

theorem trade_inner (x y : L.contragredient.Bundle) :
    ⟪L.trade x,L.trade y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [L.defining.bundle_inner,L.contragredient.bundle_inner x y]
  change (∑ i, ⟪L.defining.component i (L.trade x),L.defining.component i (L.trade y)⟫_ℂ) = _
  rw [sum_congr rfl (fun i _ ↦ L.bundle_inner (L.defining.component i (L.trade x))
      (L.defining.component i (L.trade y))),sum_comm]
  exact sum_congr rfl fun i _ ↦ (L.bundle_inner _ _).symm

theorem trade_equiv (i j : Fin n) (x : L.contragredient.Bundle) :
    L.defining.contragredient.E i j (L.trade x) =
    L.trade (L.contragredient.defining.E i j x) := by
  apply L.defining.bundle_ext
  intro a
  apply L.bundle_ext
  intro b
  rw [contragredient_apply,map_sub,defining_apply,trade_apply,trade_apply,trade_apply,
    defining_apply,map_add,contragredient_apply]
  split_ifs <;> simp only [map_zero] <;> abel

theorem trade_back (i j : Fin n) (x : L.defining.Bundle) :
    L.contragredient.defining.E i j (L.trade x) =
    L.trade (L.defining.contragredient.E i j x) := by
  have he := congrArg L.trade (L.trade_equiv i j (L.trade x))
  rw [trade_twice,trade_twice] at he
  exact he.symm

end Space
end Upq.Angular
