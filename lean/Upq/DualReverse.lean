import Upq.DualSigned
import Upq.DualSigns

/-! # Reversing the indices of the contragredient factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space
variable (L)

def reverseAux : L.Bundle →ₗ[ℂ] L.reflected.Bundle :=
  L.reflected.assemble fun i ↦ L.component i.rev

theorem reverseAux_apply (x : L.Bundle) (i : Fin n) :
    L.reflected.component i (L.reverseAux x) = L.component i.rev x := rfl

theorem reverseAux_rev (x : L.Bundle) (i : Fin n) :
    L.reflected.component i.rev (L.reverseAux x) = L.component i x := by
  rw [reverseAux_apply,Fin.rev_rev]

theorem reverseAux_inner (x y : L.Bundle) :
    ⟪L.reverseAux x,L.reverseAux y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [L.reflected.bundle_inner,L.bundle_inner x y]
  exact Equiv.sum_comp (Fin.revPerm (n := n)) (fun i ↦ ⟪L.component i x,L.component i y⟫_ℂ)

theorem reverseAux_eqv (p q : Fin n) (x : L.Bundle) :
    L.reflected.defining.E p q (L.reverseAux x) =
      L.reverseAux (L.contragredient.reflected.E p q x) := by
  apply L.reflected.bundle_ext
  intro i
  rw [defining_apply,reverseAux_apply,reverseAux_apply,reverseAux_apply,reflected_apply,
    reflected_apply,map_neg,contragredient_apply]
  simp only [Fin.rev_involutive.injective.eq_iff]
  abel

theorem reverseAux_weight (A : Order n) (hx : x ∈ L.contragredient.weight A.γ) :
    L.reverseAux x ∈ L.reflected.defining.weight A.reflected.γ := by
  rw [Order.γ_reflected]
  exact map_weight _ L.reverseAux_eqv (L.contragredient.reflected_weight hx)

theorem reverseAux_H (hl : L.Rational) (A : Order n) (hx : x ∈ L.contragredient.weight A.γ) :
    A.reflected.H L.reflected.defining (L.reverseAux x) =
    L.reverseAux (A.H L.contragredient x) := by
  rw [opposition_map hl.contragredient.reflect hl.reflect.defining _ L.reverseAux_eqv,
    A.opposite_H _ hl.contragredient _ hx]

end Space
end Upq.Angular
