import Upq.Lines

/-! # Transpositions and ordered subproducts -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable (A L u) {i j : Fin (d+1)}
    {W : Type} [AddCommGroup W] [Module ℂ W]

def sublines (t : Fin (d+1) → ℝ) (l : List (Fin (d+1))) :=
  (l.map fun k ↦ A.line L u k (t k)).prod

theorem sublines_apply (t : Fin (d+1) → ℝ) (k : Fin (d+1)) (l : List (Fin (d+1)))
    (x : (L.power (d+1)).V) :
    A.sublines L u t (k::l) x = A.line L u k (t k) (A.sublines L u t l x) := by
  rw [sublines,List.map_cons,List.prod_cons,Module.End.mul_apply]
  rfl

theorem sublines_append (t : Fin (d+1) → ℝ) (l r : List (Fin (d+1)))
    (x : (L.power (d+1)).V) :
    A.sublines L u t (l++r) x = A.sublines L u t l (A.sublines L u t r x) := by
  rw [sublines,List.map_append,List.prod_append]
  rfl

theorem sublines_weight (t : Fin (d+1) → ℝ) (l : List (Fin (d+1))) (hl : L.Rational)
    {x : (L.power (d+1)).V} (hx : x ∈ (L.power (d+1)).weight η) :
    A.sublines L u t l x ∈ (L.power (d+1)).weight η := by
  induction l with
  | nil => exact hx
  | cons k l ih =>
    rw [sublines_apply]
    exact A.line_weight L u hl ih k _

variable {l : List (Fin (d+1))} (hi : i ∉ l) (hj : j ∉ l)
include hi hj

theorem sublines_swap (t : Fin (d+1) → ℝ) (x : (L.power (d+1)).V) :
    L.shuffle (swap i j) (A.sublines L u t l x) =
      A.sublines L u t l (L.shuffle (swap i j) x) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.mem_cons,not_or] at hi hj
    rw [sublines_apply,line_shuffle,swap_apply_of_ne_of_ne (Ne.symm hi.1) (Ne.symm hj.1),
      ih hi.2 hj.2,sublines_apply]

theorem sublines_param (t : Fin (d+1) → ℝ) :
    A.sublines L u (t ∘ swap i j) l = A.sublines L u t l := by
  unfold sublines
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [Function.comp_apply,swap_apply_of_ne_of_ne (by rintro rfl; exact hi hk)
    (by rintro rfl; exact hj hk)]

end Order
end Upq.Angular
