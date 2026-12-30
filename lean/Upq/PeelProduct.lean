import Upq.VolumeRotate

/-! # Contraction through a product in the remaining positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}
def shorter (A : Order n) (L : Space n) (z : ℝ) (d : ℕ) : Module.End ℂ (L.power (d+1)).V :=
  (List.ofFn fun i : Fin d ↦ A.position L i.succ (z+i.val)).prod

variable (A L N) (f : L.Bundle →ₗ[ℂ] N.V)
    (hf : ∀ i j v, N.E i j (f v) = f (L.defining.E i j v))
include hf

theorem peel_position (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+2)).V) :
    L.peel N f (d+1) (A.position L i.succ z x) =
    A.position N i z (L.peel N f (d+1) x) := by
  rw [position_factors,L.peel_line N f hf,L.peel_line N f hf,position_factors]

theorem peel_others (z : ℝ) (x : (L.power (d+1)).V) :
    L.peel N f d (A.others L z d x) = A.fused N z (-1) d (L.peel N f d x) := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [others,fused]
    simp only [neg_one_mul,← sub_eq_add_neg]
    exact map_prod_apply _ (fun i ↦ A.peel_position L N f hf i (z-i.val)) x

end Order

namespace Space
variable (L) {N : Space n} (f : L.Bundle →ₗ[ℂ] N.V)
    (hf : ∀ i j v, N.E i j (f v) = f (L.defining.E i j v))

include hf in
theorem peel_shorter (A : Order n) (z : ℝ) (w : (L.power (d+1)).V) :
    L.peel N f d (A.shorter L z d w) =
      A.fused N z 1 d (L.peel N f d w) := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [Order.shorter,Order.fused]
    simp only [one_mul]
    exact Order.map_prod_apply _ (fun i ↦ A.peel_position L N f hf i (z+i.val)) w

end Space
end Upq.Angular
