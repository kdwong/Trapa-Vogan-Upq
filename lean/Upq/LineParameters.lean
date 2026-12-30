import Upq.LineList
import Upq.AdjacentProduct
import Upq.AdjacentSwaps

/-! # The order of the scalar arguments between symmetric tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable (A L u) {i j : Fin (d+1)}
    {W : Type} [AddCommGroup W] [Module ℂ W]

variable (f : (L.power (d+1)).V →ₗ[ℂ] W) {x : (L.power (d+1)).V}

variable {c : ℂ}

theorem swap_arguments_of_scalar (hf : ∀ y, c • f (L.shuffle (swap i j) y) = f y)
    (hx : c • L.shuffle (swap i j) x = x) (z w : ℝ) :
    f (A.line L u i z (A.line L u j w x)) = f (A.line L u i w (A.line L u j z x)) := by
  have hh := hf (A.line L u i z x)
  rw [line_shuffle,swap_apply_left,← map_smul,← map_smul,hx] at hh
  rw [show w = z+(w-z) by ring]
  rw [line_linear,line_linear,map_add,map_smul,map_add,map_smul,map_add,map_smul,hh]

section
variable (hf : ∀ i j, i ≠ j → ∀ y, c • f (L.shuffle (swap i j) y) = f y)
    (hx : ∀ i j, i ≠ j → c • L.shuffle (swap i j) x = x)
include hf hx

theorem lines_adjacent_of_scalar (he : i.val+1 = j.val) (t : Fin (d+1) → ℝ) :
    f (A.lines L u t x) = f (A.lines L u (t ∘ swap i j) x) := by
  obtain ⟨s,r,hs,hi,hj,hi',hj',hij⟩ := Hermitian.Fusion.split_adjacent_disjoint he
  have h (t : Fin (d+1) → ℝ) : A.lines L u t x =
      A.sublines L u t s (A.line L u i (t i) (A.line L u j (t j) (A.sublines L u t r x))) := by
    rw [← sublines_apply,← sublines_apply,← sublines_append,← hs,lines,List.ofFn_eq_map]
    rfl
  rw [h,h,A.sublines_param L u hi hj,A.sublines_param L u hi' hj',
    Function.comp_apply,Function.comp_apply,swap_apply_left,swap_apply_right]
  exact A.swap_arguments_of_scalar L u (c := c) (f ∘ₗ A.sublines L u t s)
    (fun y ↦ by rw [comp_apply,comp_apply,← A.sublines_swap L u hi hj,hf i j hij])
    (by rw [A.sublines_swap L u hi' hj',← map_smul,hx i j hij]) _ _

theorem lines_permute_of_scalar (t : Fin (d+1) → ℝ) (σ : Perm (Fin (d+1))) :
    f (A.lines L u (t ∘ σ) x) = f (A.lines L u t x) :=
  adjacent_swaps (fun τ ↦ f (A.lines L u (t ∘ τ) x))
    (fun τ _ _ he ↦ A.lines_adjacent_of_scalar L u f hf hx he (t ∘ τ)) σ

end

theorem lines_permute (hf : ∀ i j y, f (L.shuffle (swap i j) y) = f y)
    (hx : ∀ i j, i ≠ j → L.shuffle (swap i j) x = x)
    (t : Fin (d+1) → ℝ) (σ : Perm (Fin (d+1))) :
    f (A.lines L u (t ∘ σ) x) = f (A.lines L u t x) :=
  A.lines_permute_of_scalar L u f (c := 1)
    (fun i j _ y ↦ (one_smul _ _).trans (hf i j y))
    (fun i j h ↦ (one_smul _ _).trans (hx i j h)) t σ

end Order
end Upq.Angular
