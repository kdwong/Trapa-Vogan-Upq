import Upq.AdjacentProduct

/-! # Preservation of the symmetric and alternating subspaces -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Equiv
variable {d : ℕ} {H : Module.End ℂ V}

namespace Permutations
variable {J : Fin d → Fin d → Module.End ℂ V} (h : Permutations J) {x : V}
    (hx : ∀ i j : Fin d, i.val+1 = j.val → J i j x = x)
include h hx

theorem ordered (i j : Fin d) (hij : i < j) : J i j x = x := by
  by_cases he : i.val+1 = j.val
  · exact hx _ _ he
  let k : Fin d := ⟨j.val-1,by omega⟩
  have hk : k.val+1 = j.val := by dsimp [k]; omega
  have h₁ : i < k := by omega
  have h₂ := ordered i k h₁
  have hh := h.change k j i k x
  rw [h₂,hx k j hk,swap_apply_of_ne_of_ne h₁.ne hij.ne,swap_apply_left] at hh
  exact hh.symm
termination_by j.val-i.val
decreasing_by omega

theorem fixed (i j : Fin d) (hne : i ≠ j) : J i j x = x := by
  rcases lt_or_gt_of_ne hne with he|he
  · exact h.ordered hx _ _ he
  · rw [h.symmetric,h.ordered hx j i he]

end Permutations
namespace Fusion
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    (h : Fusion H J B)

include h
theorem preserves {x : V} (hx : ∀ i j, i ≠ j → J i j x = x)
    (i j : Fin d) (hne : i ≠ j) : J i j (products B x) = products B x := by
  refine h.toPermutations.fixed ?_ i j hne
  intro k l he
  obtain ⟨s,t,hs,hk,hl,hk',hl',hkl⟩ := split_adjacent_disjoint he
  rw [products,List.ofFn_eq_map,hs,List.map_append,List.prod_append,Module.End.mul_apply]
  apply h.fixed_away hk hl
  simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
  exact h.fixed_pair he (h.fixed_away hk' hl' (hx k l hkl))

end Fusion
end Upq.Hermitian
