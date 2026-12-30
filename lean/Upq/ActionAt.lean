import Upq.PureTensor
import Upq.Position
import Upq.PolynomialMap

/-! # Tensor coordinates of the universal polynomial at one position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Space
variable {p n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} (L : Space n) {S : (L.power (d+1)).V →ₗ[ℂ] V}

namespace Angular.Space
def actionAt (E : Compact.Action p n V) (i : Fin (d+1)) (z : ℝ)
    (S : (L.power (d+1)).V →ₗ[ℂ] V) : (L.power (d+1)).V →ₗ[ℂ] V :=
  (L.power d).auxiliary E z (S ∘ₗ L.shuffle (swap 0 i)) ∘ₗ L.shuffle (swap 0 i)

theorem exchange_index (i : Fin (d+1)) (a : Indices (d+1) n) (j : Fin n) :
    Function.update (a ∘ swap 0 i) 0 j ∘ swap 0 i = Function.update a i j := by
  have hh := Function.update_comp_eq_of_injective (a ∘ swap 0 i) (swap 0 i).injective i j
  rw [swap_apply_right] at hh
  have he : (a ∘ swap 0 i) ∘ swap 0 i = a := funext fun k ↦ by
    simp only [Function.comp_apply,swap_apply_self]
  rw [hh,he]

theorem auxiliary_entry (a : Indices (d+1) n) (z : ℝ) (v : L.V) :
    (L.power d).auxiliary E z S (L.elementary a v) =
      ∑ j, quad E (offset p n-z) (a 0) j (S (L.elementary (Function.update a 0 j) v)) := by
  rw [elementary_next,auxiliary_apply]
  apply sum_congr rfl
  intro j _
  rw [elementary_next,Function.update_self,Fin.tail_update_zero]

theorem action_entry (i : Fin (d+1)) (z : ℝ) (a : Indices (d+1) n) (v : L.V) :
    L.actionAt E i z S (L.elementary a v) =
      ∑ j, quad E (offset p n-z) (a i) j (S (L.elementary (Function.update a i j) v)) := by
  rw [actionAt,comp_apply,shuffle_elementary,swap_inv,auxiliary_entry,
    Function.comp_apply,swap_apply_left]
  apply sum_congr rfl
  intro j _
  rw [comp_apply,shuffle_elementary,swap_inv,exchange_index]

end Angular.Space
end Upq
