import Upq.ActionAt

/-! # Coordinates for two distinct defining positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Space
variable {p n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} (L : Space n) {S : (L.power (d+1)).V →ₗ[ℂ] V}

namespace Angular.Space
variable {i k : Fin (d+1)} (hne : i ≠ k)

include hne
theorem swap_indices (a : Indices (d+1) n) (j l : Fin n) :
    Function.update (Function.update (a ∘ swap i k) i j) k l =
    Function.update (Function.update a i j) k l := by
  funext t
  by_cases ht : t = k
  · simp [ht]
  by_cases hh : t = i
  · simp [hh,hne]
  simp [Function.update_of_ne ht,Function.update_of_ne hh,swap_apply_of_ne_of_ne hh ht]

theorem swap_inputs (a : Indices (d+1) n) (j l : Fin n) :
    Function.update (Function.update a k j) i l ∘ swap i k =
    Function.update (Function.update a i j) k l := by
  funext t
  by_cases ht : t = k
  · simp [ht]
  by_cases hh : t = i
  · simp [hh,hne,hne.symm]
  simp [Function.update_of_ne ht,Function.update_of_ne hh,swap_apply_of_ne_of_ne hh ht]

theorem action_pair (z w : ℝ) (a : Indices (d+1) n) (v : L.V) :
    L.actionAt E i z (L.actionAt E k w S) (L.elementary a v) =
    ∑ j, ∑ l, quad E (offset p n-z) (a i) j (quad E (offset p n-w) (a k) l
      (S (L.elementary (Function.update (Function.update a i j) k l) v))) := by
  rw [action_entry]
  apply sum_congr rfl
  intro j _
  rw [action_entry,Function.update_of_ne hne.symm,map_sum]

end Angular.Space
end Upq
