import Upq.ReverseOrder

/-! # A linear factor in any defining position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}

namespace Space
theorem shuffle_down (L : Space n) {σ : Perm (Fin (d+1))} (hσ : σ 0 = 0)
    (A : Order n) (u : Weight n) (z : ℝ) (x : (L.power (d+1)).V) :
    L.shuffle σ (A.down (L.power d) u z x) = A.down (L.power d) u z (L.shuffle σ x) := by
  obtain ⟨τ,ht⟩ := fixing_zero hσ
  rw [L.shuffle_tail hσ ht,L.shuffle_tail hσ ht]
  exact (A.tensor_down _ _ _ _ (L.shuffle_equiv τ) _).symm
end Space

namespace Order
variable (A) (L) (u)

def line (i : Fin (d+1)) (z : ℝ) : Module.End ℂ (L.power (d+1)).V :=
  L.shuffle (swap 0 i) * A.down (L.power d) u z * L.shuffle (swap 0 i)

theorem line_apply (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    A.line L u i z x = L.shuffle (swap 0 i) (A.down (L.power d) u z (L.shuffle (swap 0 i) x)) := rfl

theorem line_first (z : ℝ) (x : (L.power (d+1)).V) :
    A.line L u 0 z x = A.down (L.power d) u z x := by
  rw [line_apply,show swap (0:Fin (d+1)) 0 = 1 from swap_self _,L.shuffle_one,L.shuffle_one]

theorem line_at (σ : Perm (Fin (d+1))) (z : ℝ) (x : (L.power (d+1)).V) :
    A.line L u (σ 0) z (L.shuffle σ x) = L.shuffle σ (A.down (L.power d) u z x) := by
  have he : (swap 0 (σ 0) * σ) 0 = 0 := by rw [Perm.mul_apply,swap_apply_right]
  rw [line_apply,L.shuffle_product,← L.shuffle_down he,L.shuffle_product,← mul_assoc,
    swap_mul_self,one_mul]

theorem line_shuffle (σ : Perm (Fin (d+1))) (i : Fin (d+1)) (z : ℝ)
    (x : (L.power (d+1)).V) :
    L.shuffle σ (A.line L u i z x) = A.line L u (σ i) z (L.shuffle σ x) := by
  have e := A.line_at L u (σ * swap 0 i) z (L.shuffle (swap 0 i) x)
  rw [Perm.mul_apply,swap_apply_left,L.shuffle_product,mul_assoc,swap_mul_self,mul_one] at e
  rw [line_apply,L.shuffle_product,e]

theorem line_weight (hl : L.Rational) {x : (L.power (d+1)).V}
    (hx : x ∈ (L.power (d+1)).weight η) (i : Fin (d+1)) (z : ℝ) :
    A.line L u i z x ∈ (L.power (d+1)).weight η :=
  L.shuffle_weight _ (A.down_weight u z (hl.power d) (L.shuffle_weight _ hx))

theorem line_linear (i : Fin (d+1)) (z w : ℝ) (x : (L.power (d+1)).V) :
    A.line L u i (z+w) x = A.line L u i z x + (w:ℂ) • x := by
  rw [line_apply,down_linear,map_add,map_smul,L.shuffle_product,swap_mul_self,L.shuffle_one]
  rfl

end Order
end Upq.Angular
