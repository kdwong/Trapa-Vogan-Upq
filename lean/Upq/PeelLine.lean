import Upq.PeelAction

/-! # Naturality of each remaining linear factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}

namespace Space
variable (L N) (f : L.Bundle →ₗ[ℂ] N.V)
    (hf : ∀ i j v, N.E i j (f v) = f (L.defining.E i j v))
include hf

theorem peel_weight {x : (L.power (d+1)).V} (hx : x ∈ (L.power (d+1)).weight η) :
    L.peel N f d x ∈ (N.power d).weight η := by
  intro i
  rw [peel_equiv L N f hf,hx,map_smul]

theorem peel_line0 (A : Order n) (u : Weight n) (z : ℝ) (x : (L.power (d+2)).V) :
    L.peel N f (d+1) (A.line L u (Fin.succ 0) z x) =
      A.line N u (0 : Fin (d+1)) z (L.peel N f (d+1) x) := by
  rw [peel_next,A.line_shuffle,swap_apply_right,A.line_first,A.line_first,peel_next]
  exact (A.tensor_down (L.power (d+1)) u z _ (L.peel_equiv N f hf d) _).symm

theorem peel_line (A : Order n) (u : Weight n) (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+2)).V) :
    L.peel N f (d+1) (A.line L u i.succ z x) =
      A.line N u i z (L.peel N f (d+1) x) := by
  have h := congrArg (L.peel N f (d+1))
    (A.line_shuffle L u (swap (Fin.succ 0) i.succ) (Fin.succ 0) z
      (L.shuffle (swap (Fin.succ 0) i.succ) x))
  rw [swap_apply_left,shuffle_product,swap_mul_self,shuffle_one] at h
  rw [← h,peel_swap,L.peel_line0 N f hf,peel_swap,A.line_first,A.line_apply]

end Space
end Upq.Angular
