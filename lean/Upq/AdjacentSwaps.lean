import Upq.OppositionWord
import Mathlib.GroupTheory.Perm.Sign

/-! # Independence of order from invariance under adjacent swaps -/

namespace Upq.Angular
open Equiv
variable {n : ℕ} {X : Sort*} (f : Perm (Fin n) → X)
    (h : ∀ σ (i j : Fin n), i.val+1 = j.val → f σ = f (σ * swap i j))
include h

theorem separated_swaps (σ : Perm (Fin n)) (i j : Fin n) (hij : i < j) :
    f σ = f (σ * swap i j) := by
  by_cases he : i.val+1 = j.val
  · exact h σ i j he
  let k : Fin n := ⟨j.val-1,by omega⟩
  have hk : k.val+1 = j.val := by dsimp [k]; omega
  have h₁ : i < k := by omega
  have h₂ := separated_swaps (σ * swap k j) i k h₁
  refine (h σ k j hk).trans (h₂.trans ((h _ k j hk).trans ?_))
  rw [mul_assoc σ (swap k j) (swap i k),mul_assoc σ,
    swap_mul_swap_mul_swap h₁.ne hij.ne,swap_comm j i]
termination_by j.val-i.val
decreasing_by omega

theorem adjacent_swaps (σ : Perm (Fin n)) : f σ = f 1 := by
  suffices hs : ∀ τ : Perm (Fin n), f τ⁻¹ = f 1 by simpa using hs σ⁻¹
  intro τ
  induction τ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul τ i j hij ih =>
    rw [mul_inv_rev,show (swap i j)⁻¹ = swap i j by rfl]
    rcases lt_or_gt_of_ne hij with ht|ht
    · exact (separated_swaps f h _ i j ht).symm.trans ih
    · rw [swap_comm]
      exact (separated_swaps f h _ j i ht).symm.trans ih

end Upq.Angular
