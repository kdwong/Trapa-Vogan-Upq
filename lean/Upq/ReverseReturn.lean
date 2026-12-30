import Upq.DualMetric
import Upq.AdjugateIdentity

/-! # Recovering a defining multiplicity from a reflected dual multiplicity -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space

theorem reflected_twice (L : Space n) : L.reflected.reflected = L := by
  unfold reflected
  simp only [Fin.rev_rev,neg_neg]

theorem reflect_surj (L : Space n) (hl : L.Rational) :
    ∃ M : Space n, M.Rational ∧ M.reflected = L :=
  ⟨L.reflected,hl.reflect,L.reflected_twice⟩

variable (L)

abbrev backAux : L.reflected.Bundle →ₗ[ℂ] L.Bundle := L.reflected.reverseAux

theorem back_reverse (x : L.Bundle) : L.backAux (L.reverseAux x) = x := by
  apply L.bundle_ext
  intro i
  exact L.reverseAux_rev x i

theorem reverse_back (x : L.reflected.Bundle) : L.reverseAux (L.backAux x) = x := by
  apply L.reflected.bundle_ext
  intro i
  exact L.reflected.reverseAux_rev x i

theorem back_weight (A : Order n) {x : L.reflected.Bundle}
    (hx : x ∈ L.reflected.defining.weight A.reflected.γ) :
    L.backAux x ∈ L.contragredient.weight A.γ := by
  have h (i : Fin n) := hx i.rev
  intro i
  apply (Function.LeftInverse.injective (show Function.LeftInverse L.backAux L.reverseAux
    from L.back_reverse))
  have he := L.reverseAux_eqv i.rev i.rev (L.backAux x)
  rw [L.reverse_back,h,reflected_apply,Fin.rev_rev,map_neg] at he
  rw [map_smul,L.reverse_back,← neg_inj,← he,Order.γ_reflected,opposite,Fin.rev_rev,
    Int.cast_neg,neg_smul]

end Space
namespace Order

theorem reflected_twice (A : Order n) : A.reflected.reflected = A := by
  have hr : A.reflected.reflected.row = A.row := by funext i; simp [reflected]
  have hσ : A.reflected.reflected.σ = A.σ := by ext; simp
  exact congrArg₂ Order.mk hr hσ

theorem reflected_delta (A : Order n) (z : ℝ) : A.reflected.delta (-z) = A.delta z := by
  rw [delta,delta,← Equiv.prod_comp (Fin.revPerm (n := n))]
  refine prod_congr rfl fun i _ ↦ ?_
  change (-z - A.reflected.upperEnd i.rev) * (-z - A.reflected.lowerEnd i.rev) = _
  rw [rev_upper,rev_lower,Int.cast_neg,Int.cast_neg]
  ring

end Order
end Upq.Angular
