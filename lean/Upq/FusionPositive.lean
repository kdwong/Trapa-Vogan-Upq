import Upq.SharpProduct

/-! # Lemma 7.4 for any finite Hermitian multiplicity space -/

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

theorem nonnegative {x : V} (hx : ∀ i j, i ≠ j → J i j x = x) :
    0 ≤ (⟪H (products B x),x⟫_ℂ).re := by
  induction d generalizing H with
  | zero =>
    simp only [products,List.ofFn_zero,List.prod_nil,Module.End.one_apply]
    exact h.metric.2 _
  | succ d ih =>
    have hp := ih h.step (fun i j hij ↦ hx i.succ j.succ (Fin.succ_injective _ |>.ne hij))
    obtain ⟨c,hc,he⟩ := h.common_scalar
    rw [he x hx,map_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul] at hp
    rw [products,List.ofFn_succ,List.prod_cons,Module.End.mul_apply,Fin.val_zero,Nat.cast_zero]
    exact nonneg_of_mul_nonneg_right hp hc

end Fusion
end Upq.Hermitian
