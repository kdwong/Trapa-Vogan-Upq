import Upq.CorrectedLine

/-! # Commutation of the corrected operators -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}
namespace LinearExchange
variable (he : A.LinearExchange u) (hl : L.Rational)
include he hl


theorem line_corrected (h : i < j) (hx : x ∈ (L.power (d+1)).weight A.γ) (z w : ℝ) :
    A.line L u i z (A.corrected L u j w x) = A.corrected L u j w (A.line L u i z x) := by
  have hh (v : (L.power (d+1)).V) : A.corrected L u j w v =
      (A.line L u j w v + L.shuffle (swap i j) v) +
      ∑ k ∈ (Iio j).erase i, L.shuffle (swap k j) v := by
    rw [corrected_apply,add_assoc,add_sum_erase _ (fun k ↦ L.shuffle (swap k j) v) (mem_Iio.mpr h)]
  rw [hh,hh,map_add,he.corrected_pair hl h.ne hx,map_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [line_shuffle,swap_apply_of_ne_of_ne (mem_erase.mp hk).1.symm h.ne]

theorem corrected_lt (h : i < j) (hx : x ∈ (L.power (d+1)).weight A.γ) (z w : ℝ) :
    A.corrected L u i z (A.corrected L u j w x) =
      A.corrected L u j w (A.corrected L u i z x) := by
  rw [A.corrected_apply L u i,A.corrected_apply L u i,map_add,he.line_corrected hl h hx,map_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  exact A.corrected_swap L u h ((mem_Iio.mp hk).trans h) _ _

theorem corrected_commute (i j : Fin (d+1)) (hx : x ∈ (L.power (d+1)).weight A.γ) (z w : ℝ) :
    A.corrected L u i z (A.corrected L u j w x) =
      A.corrected L u j w (A.corrected L u i z x) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact he.corrected_lt hl h hx z w
  · have eq (y : (L.power (d+1)).V) : A.corrected L u i w y =
        A.corrected L u i z y + ((w-z:ℝ):ℂ) • y := by
      rw [corrected_apply,corrected_apply,← add_right_comm,← line_linear,add_sub_cancel]
    rw [eq,eq,map_add,map_smul]
  · exact (he.corrected_lt hl h hx w z).symm

end LinearExchange
end Order
end Upq.Angular
