import Upq.FallingFirstEntry

/-! # Tensor entries of a linear factor in an arbitrary position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}
open Function

theorem update_permute (a : Indices d n) (σ : Perm (Fin d)) (i : Fin d) (j : Fin n) :
    update (a ∘ σ) i j = update a (σ i) j ∘ σ := by
  funext b
  by_cases hb : b = i
  · subst b; simp
  · rw [update_of_ne hb,Function.comp_apply,Function.comp_apply,update_of_ne (σ.injective.ne hb)]

theorem swap_permute (a : Indices d n) (σ : Perm (Fin d)) (i k : Fin d) :
    (a ∘ σ) ∘ swap i k = (a ∘ swap (σ i) (σ k)) ∘ σ := by
  funext b
  simp only [Function.comp_apply,σ.injective.swap_apply]

theorem line_entry (A : Order n) (L : Space n) (u : Weight n) (a : Indices (d+1) n)
    (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    L.entry a (A.line L u i z x) = ((z:ℂ)-u (a i)) • L.entry a x -
      ∑ j with A.earlier j (a i), (L.E j (a i) (L.entry (update a i j) x) +
        ∑ k, if j = a k then L.entry (a ∘ swap i k) x else 0) := by
  let σ : Perm (Fin (d+1)) := swap 0 i
  have hs : σ 0 = i := swap_apply_left _ _
  have he (b : Indices (d+1) n) : L.entry (b ∘ σ) (L.shuffle σ x) = L.entry b x := by
    rw [← L.entry_shuffle,shuffle_product,show σ * σ = 1 from swap_mul_self _ _,shuffle_one]
  rw [line_apply,L.entry_shuffle,down_entry]
  simp only [update_permute a (swap 0 i),swap_permute a (swap 0 i),
    Function.comp_apply,swap_apply_left]
  unfold σ at he
  simp only [he]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact Equiv.sum_comp σ (fun k ↦ if j = a k then L.entry (a ∘ swap i k) x else 0)

end Order
end Upq.Angular
