import Upq.FusionPositive

/-! # Adjointness on the symmetric or alternating subspace -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Equiv
variable {d : ℕ} {H : Module.End ℂ V}

namespace Fusion
variable [FiniteDimensional ℂ V]
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    (h : Fusion H J B)

include h

theorem hermitian {x y : V} (hx : ∀ i j, i ≠ j → J i j x = x)
    (hy : ∀ i j, i ≠ j → J i j y = y) :
    ⟪H (products B x),y⟫_ℂ = ⟪x,H (products B y)⟫_ℂ := by
  induction d generalizing H with
  | zero =>
    simp only [products,List.ofFn_zero,List.prod_nil,Module.End.one_apply]
    exact h.metric.1 _ _
  | succ d ih =>
    have hp := ih h.step (fun i j hij ↦ hx i.succ j.succ (Fin.succ_injective _ |>.ne hij))
      (fun i j hij ↦ hy i.succ j.succ (Fin.succ_injective _ |>.ne hij))
    obtain ⟨c,hc,he⟩ := h.common_scalar
    rw [he x hx,he y hy,map_smul,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal] at hp
    simp only [products,List.ofFn_succ,List.prod_cons,Module.End.mul_apply,Fin.val_zero,Nat.cast_zero]
    exact mul_left_cancel₀ (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne') hp

end Fusion
end Upq.Hermitian
