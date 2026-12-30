import Upq.SpreadExchange

/-! # The transposition correction for two linear factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

theorem line_at_zero (A : Order n) (L : Space n) (u : Weight n)
    (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    A.line L u i z x = A.line L u i 0 x + (z:ℂ) • x := by
  simpa only [zero_add] using A.line_linear L u i 0 z x

theorem LinearExchange.corrected_pair (he : A.LinearExchange u) (hl : L.Rational)
    (hne : i ≠ j) (hx : x ∈ (L.power (d+1)).weight A.γ) (z w : ℝ) :
    A.line L u i z (A.line L u j w x + L.shuffle (swap i j) x) =
      A.line L u j w (A.line L u i z x) + L.shuffle (swap i j) (A.line L u i z x) := by
  have h := he hl hne hx 1 0
  have h₁ (k : Fin (d+1)) (v : (L.power (d+1)).V) :
      A.line L u k 1 v = A.line L u k 0 v + v := by
    rw [line_at_zero,Complex.ofReal_one,one_smul]
  rw [Angular.difference,Complex.ofReal_zero,Complex.ofReal_one,sub_zero,one_smul,
    one_smul,line_shuffle,swap_apply_left,line_shuffle,swap_apply_right,
    h₁,h₁,h₁,h₁,map_add,map_add] at h
  simp only [A.line_at_zero L u i z,A.line_at_zero L u j w,map_add,map_smul]
  rw [line_shuffle,swap_apply_left]
  apply sub_eq_zero.mp
  rw [← h]
  module

end Order
end Upq.Angular
