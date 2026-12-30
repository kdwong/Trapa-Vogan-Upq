import Upq.ActionPair
import Upq.ExchangeIdentity

/-! # The interchange relation on the multiplicity maps -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Space
variable {p n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} (L : Space n) {S : (L.power (d+1)).V →ₗ[ℂ] V}

namespace Angular.Space
theorem action_interchange (h : TensorPair.MatrixUnits E)
    (hs : LowerMap (L.power (d+1)) E S) {i k : Fin (d+1)} (hne : i ≠ k)
    (z w : ℝ) (a : Indices (d+1) n) (v : L.V) :
    ((z:ℂ) - w) • L.actionAt E i z (L.actionAt E k w S) (L.elementary a v) +
      L.actionAt E i z (L.actionAt E k w S) (L.shuffle (swap i k) (L.elementary a v)) =
    ((z:ℂ) - w) • L.actionAt E k w (L.actionAt E i z S) (L.elementary a v) +
      L.actionAt E k w (L.actionAt E i z (S ∘ₗ L.shuffle (swap i k))) (L.elementary a v) := by
  rw [shuffle_elementary,swap_inv,action_pair L hne,action_pair L hne,
    action_pair L hne.symm,action_pair L hne.symm]
  conv_rhs => lhs; rhs; rw [sum_comm]
  rw [smul_sum,smul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [smul_sum,smul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [Function.comp_apply,Function.comp_apply,swap_apply_left,swap_apply_right,
    swap_indices hne,comp_apply,shuffle_elementary,swap_inv,swap_inputs hne,
    Function.update_comm hne.symm]
  exact auxiliary_exchange h (fun a b ↦ hs.fixed a b _) z w (a i) j (a k) l

end Angular.Space
end Upq
