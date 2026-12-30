import Upq.ReducedEquivariant

/-! # Positivity of the corrected rectangular contribution -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)
variable {q : (S.oldDual M).Bundle} {x : M.paired.V}
variable {M} (hm : M.Rational)
include hm

theorem reduced_cap_zero (hs : S.tailIndex M q) :
    M.subCap S.head (S.F M.contragredient (S.reducedR M q)) = 0 := by
  rw [subCap_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  have he := opposition_map (hm.contragredient.subrank S.inj_old) (hm.subrank S.inj_old)
    (M.component (S.head i)) (S.head_proj M i) B
    ((S.headDual M).component i (S.reducedR M q))
  rw [S.reducedR_zero hs,map_zero] at he
  exact he.symm

theorem reduced_orthogonal (hs : S.tailIndex M q) :
    ⟪S.F M.contragredient (S.reducedR M q),S.R M.contragredient q⟫_ℂ =
    ⟪S.F M.contragredient (S.reducedR M q),S.reducedR M q⟫_ℂ := by
  conv_rhs => rhs; rw [reducedR_apply]
  rw [inner_add_right,← inner_conj_symm _ (M.subCup S.head _),subCup_inner,
    S.reduced_cap_zero hm hs,inner_zero_right,map_zero,add_zero]

theorem reduced_positive (hb : B.Presents D) (hp : Opposition.positive D)
    (hs : S.tailIndex M q) (hq : q ∈ (S.oldDual M).defining.weight B.γ) :
    0 ≤ (⟪B.H (S.oldDual M).defining
      (S.T M.contragredient (S.reducedR M q)),q⟫_ℂ).re := by
  rw [S.HT hm.contragredient,← inner_conj_symm _ q,
    ← S.RT hm.contragredient,inner_conj_symm,S.reduced_orthogonal hm hs,
    (S.headDual M).bundle_inner,Complex.re_sum]
  exact sum_nonneg fun i _ ↦ hp B hb _ (hm.contragredient.subrank S.inj_old) _
    (S.reduced_weight hm hq i)

end FrontSplit
end Upq.Angular.Order
