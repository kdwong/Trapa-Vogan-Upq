import Upq.DerivedLift

/-! # Adding the two Pieri maps in Proposition 12.2 -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}


def shiftK (L : Space n) (b : ℤ) (d : ℕ) : Module.End ℂ (L.power (d+1)).V :=
  (L.power d).K b + L.transferSum d

theorem shiftK_apply (L : Space n) (b : ℤ) (w : (L.power (d+1)).V) :
    L.shiftK b d w = (L.power d).K b w + L.transferSum d w := rfl

theorem shiftK_rebase (L : Space n) (b : ℤ) (w : (L.power (d+1)).V) :
    L.rebase d (L.shiftK b d w) = L.peel L.defining (L.K (b+1)) d w := by
  rw [shiftK_apply,transferSum_apply,peel_K,K_apply,K_apply,Int.cast_add,Int.cast_one,
    add_smul,one_smul]
  congr 1
  abel

namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

theorem lift_sum (w : (L.power (d+1)).V) :
    F.upper.layer.φ hm.defining (d+1) w +
      (F.derived hm).layer.φ hm.defining d (L.rebase d w) =
        F.tailLift hm d (L.shiftK b d w) := by
  rw [F.upper_φ hm,F.derived_lift hm,L.shiftK_apply]
  apply M.bundle_ext
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [map_add,map_add,M.insert_apply,if_pos rfl,F.tail_zero hm,add_zero,F.K_tail_zero hm,
      add_neg_cancel,F.tail_zero hm]
  | succ i =>
    rw [map_add,map_add,M.insert_apply,if_neg (Fin.succ_ne_zero _).symm,zero_add,
      F.K_tail_old hm,map_add,map_add]
    exact add_comm _ _

theorem upper_exchange (w : (L.power (d+1)).V) :
    M.K b (M.insertAt 0 (F.layer.φ hm (d+1) w)) =
      -M.K b (F.tailLift hm d (L.transferSum d w)) := by
  have he := F.upper_K hm w
  rw [F.upper_φ hm,map_add] at he
  exact add_eq_zero_iff_eq_neg.mp he

end HeadMap
end Upq.Angular.Space
