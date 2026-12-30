import Upq.Fusion

/-! # The next positive form and the adjoint of the new family -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Equiv
variable {d : ℕ} {H : Module.End ℂ V}

namespace Fusion
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    (h : Fusion H J B)

include h

theorem two {i j : Fin d} (hne : i ≠ j) : TwoFactors H (B i 0) (J i j) (B j) := by
  refine ⟨h.metric,h.positive _,h.positive _,h.swapAdj _ _,h.twice _ _,?_,
    h.adj _,h.cont _,?_,?_,?_⟩
  · intro x
    rw [h.action,swap_apply_left,h.twice]
  · intro t ht
    simpa using h.regular j 0 t ht
  · intro t x
    have he := h.exchange i j hne 0 t x
    rw [zero_sub,numerical_neg,numerical_neg,map_neg,map_neg,neg_inj] at he
    exact he
  · intro x
    simpa only [numerical_apply,Complex.ofReal_one,one_smul] using h.reverse hne 1 x

theorem swap_form (i j : Fin d) (x y : V) : ⟪H (J i j x),y⟫_ℂ = ⟪H x,J i j y⟫_ℂ := by
  rw [h.metric.1 x]
  exact h.swapAdj i j x y

theorem num_form (i j : Fin d) (t : ℝ) (x y : V) :
    ⟪H (numerical (J i j) t x),y⟫_ℂ = ⟪H x,numerical (J i j) t y⟫_ℂ := by
  rw [numerical_apply,numerical_apply,map_add,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,Complex.conj_ofReal,inner_smul_right,h.swap_form]

theorem op_form (i : Fin d) (t : ℝ) (x y : V) : ⟪H (B i t x),y⟫_ℂ = ⟪H x,B i t y⟫_ℂ := by
  rw [h.metric.1 x]
  exact h.adj i t x y

theorem new_adj {i j : Fin d} (hne : i ≠ j) (t : ℝ) :
    (H * B i 0 * (B j t * numerical (J i j) t)).IsSymmetric := by
  intro x y
  simp only [Module.End.mul_apply]
  rw [h.reverse hne,h.num_form,h.op_form,h.op_form,h.metric.1]

theorem new_swap {i j k : Fin d} (hi : k ≠ i) (hj : k ≠ j) :
    (H * B k 0 * J i j).IsSymmetric := by
  intro x y
  simp only [Module.End.mul_apply]
  rw [← h.away hi hj,h.swap_form,h.op_form,h.metric.1]

end Fusion
end Upq.Hermitian
