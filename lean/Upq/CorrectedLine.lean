import Upq.PairCorrection
import Upq.SignedSwap

/-! # Adding the sum of all earlier transpositions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

variable (A L u)

def corrected (i : Fin (d+1)) (z : ℝ) :=
  A.line L u i z + ∑ k ∈ Iio i, L.shuffle (swap k i)

theorem corrected_apply (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    A.corrected L u i z x =
      A.line L u i z x + ∑ k ∈ Iio i, L.shuffle (swap k i) x := by
  rw [corrected,LinearMap.add_apply,LinearMap.sum_apply]

theorem corrected_weight (hl : L.Rational) (hx : x ∈ (L.power (d+1)).weight η)
    (i : Fin (d+1)) (z : ℝ) : A.corrected L u i z x ∈ (L.power (d+1)).weight η := by
  rw [corrected_apply]
  exact Submodule.add_mem _ (A.line_weight L u hl hx _ _)
    (Submodule.sum_mem _ fun _ _ ↦ L.shuffle_weight _ hx)

theorem corrected_swap {k : Fin (d+1)} (hi : i < j) (hk : k < j) (w : ℝ)
    (x : (L.power (d+1)).V) :
    L.shuffle (swap k i) (A.corrected L u j w x) =
      A.corrected L u j w (L.shuffle (swap k i) x) := by
  have hs : swap k i j = j := swap_apply_of_ne_of_ne hk.ne' hi.ne'
  have ht (l) (hl : l ∈ Iio j) : swap k i l ∈ Iio j := by
    by_cases h : l = k
    · rw [h,swap_apply_left]; exact mem_Iio.mpr hi
    by_cases h' : l = i
    · rw [h',swap_apply_right]; exact mem_Iio.mpr hk
    rw [swap_apply_of_ne_of_ne h h']
    exact hl
  rw [corrected_apply,corrected_apply,map_add,map_sum,line_shuffle,hs]
  congr 1
  refine sum_bij (fun l _ ↦ swap k i l) ht
    (fun _ _ _ _ e ↦ (swap k i).injective e)
    (fun l hl ↦ ⟨_,ht l hl,swap_apply_self _ _ _⟩) ?_
  intro l _
  rw [shuffle_swap,hs]

end Order
end Upq.Angular
