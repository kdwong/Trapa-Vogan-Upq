import Upq.LiftSum
import Upq.FrontBlocks

/-! # The off-diagonal terms of the two triangles on a lower layer -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)


theorem tail_tensor (w : (L.power (d+1)).V) :
    M.remainder 0 (F.tailLift hm d w) =
      (L.power d).tensorMap (M.omitAt 0) (F.layer.φ hm d) w := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [M.remainder_apply,Fin.zero_succAbove,F.tail_old hm,tensor_component]

theorem tail_polynomial (A : Order n) (z : ℝ) (w : (L.power (d+1)).V) :
    A.P (M.omitAt 0) z (M.remainder 0 (F.tailLift hm d w)) =
      M.remainder 0 (F.tailLift hm d (A.P (L.power d) z w)) := by
  rw [F.tail_tensor hm,F.tail_tensor hm]
  apply tensor_polynomial
  intro i j y
  change M.E ((0 : Fin (n+1)).succAbove i) ((0 : Fin (n+1)).succAbove j) _ = _
  rw [Fin.zero_succAbove,Fin.zero_succAbove,F.layer.φ_old hm]

theorem tail_contract (w : (L.power (d+1)).V) :
    M.rowContraction 0 (M.remainder 0 (F.tailLift hm d w)) = F.layer.φ hm (d+1) w := by
  have he := F.K_tail_zero hm w
  rw [K_apply,map_sub,map_smul,F.tail_zero hm,smul_zero,Order.casimir_apply,Fin.sum_univ_succ,
    F.tail_zero hm,map_zero,zero_add,zero_sub,neg_inj] at he
  rw [contraction_apply]
  simp only [Fin.zero_succAbove]
  exact he

theorem tail_expand (w : (L.power (d+1)).V) :
    M.rowExpansion 0 (F.layer.φ hm (d+1) w) =
      M.remainder 0 (F.tailLift hm d ((L.power d).K b (L.transferSum d w))) := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [M.expansion_apply,M.remainder_apply,Fin.zero_succAbove,← F.K_tail_old hm]
  have he := congrArg (M.component i.succ) (F.upper_exchange hm w)
  rw [K_apply,map_sub,map_smul,M.insert_apply,if_neg (Fin.succ_ne_zero _).symm,smul_zero,
    zero_sub,Order.casimir_apply,map_neg,neg_inj] at he
  simpa only [M.insert_apply,apply_ite (M.E _ _),map_zero,sum_ite_eq,mem_univ,if_true] using he

end HeadMap
end Upq.Angular.Space
