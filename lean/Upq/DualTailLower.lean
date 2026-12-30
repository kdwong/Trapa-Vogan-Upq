import Upq.DualTailMap
import Upq.EndpointRadical

/-! # Lowering from the zeroth coordinate of the dual polynomial -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

theorem dualSlice_swap (i : Fin n) (w : (L.carried (d+1)).V) :
    L.dualSlice (d+1) i w =
    (L.power d).defining.component i ((L.power d).trade (L.frontPair d w)) := by
  rw [dualSlice,comp_apply,outer_swap]
  rfl

theorem dualSlice_cup (i : Fin n) (p : (L.power d).V) :
    L.dualSlice (d+1) i (L.pairCup d p) = (L.power d).insertAt i p := by
  apply (L.power d).bundle_ext
  intro j
  rw [dualSlice_swap,pairCup,comp_apply,pair_undo,trade_apply,cup_apply,
    insert_apply,insert_apply]
  simp only [eq_comm]

variable {L}
namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

theorem oldLift_cup (p : (L.power d).V) :
    F.oldLift hm (d+1) (L.pairCup d p) = M.lowerIntoTail (F.layer.φ hm d p) := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [F.oldLift_apply hm,dualSlice_cup,LayerMap.φ_insert,M.lowerIntoTail_apply]

theorem oldLift_permute (σ : Perm (Fin d)) (w : (L.carried d).V) :
    F.oldLift hm d (L.contragredient.shuffle σ w) = F.oldLift hm d w := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [F.oldLift_apply hm,F.oldLift_apply hm,dualSlice,comp_apply,outer_permute,
    tensor_component,F.layer.φ_shuffle hm]
  rfl

theorem oldLift_lower (p : (L.power d).V) :
    F.oldLift hm (d+1) (L.symCup d p) = M.lowerIntoTail (F.layer.φ hm d p) := by
  rw [symCup,LinearMap.smul_apply,comp_apply,map_smul,transferSum_apply,map_add,map_sum]
  simp only [F.oldLift_permute hm _ (L.pairCup d p),sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  have succ_smul_h (v : (M.omitAt 0).Bundle) :
      (↑(d+1:ℕ):ℂ) • v = (d:ℂ) • v + v := by rw [Nat.cast_succ,add_smul,one_smul]
  rw [add_comm (F.oldLift hm (d+1) _),← succ_smul_h,inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero d),F.oldLift_cup hm]

end HeadMap
end Space
end Upq.Angular
