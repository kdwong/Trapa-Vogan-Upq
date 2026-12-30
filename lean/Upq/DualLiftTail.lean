import Upq.DualHeadMap
import Upq.LowerFront
import Upq.PairContraction

/-! # The old components of the dual lowering map -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space

def dualSlice (L : Space n) (d : ℕ) (i : Fin n) :=
  (L.power d).component i ∘ₗ L.outerDual d

theorem slice_succ (L : Space n) (w : (L.carried (d+1)).V) (i j : Fin n) :
    (L.power d).component j (L.dualSlice (d+1) i w) =
    L.dualSlice d i ((L.carried d).component j w) := by
  apply L.entries_ext
  intro a
  rw [dualSlice,dualSlice,comp_apply,comp_apply,← entry_cons,outerDual_entry,
    outerDual_entry,entry_cons]

theorem pairCap_slices (L : Space n) (w : (L.carried (d+1)).V) :
    L.pairCap d w = ∑ i, L.dualSlice d i ((L.carried d).component i w) := by
  rw [pairCap,comp_apply,cap_apply]
  rfl

namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

theorem dualLift_old (i : Fin n) (w : (L.carried d).V) :
    M.component i.succ (F.dualLift hm d w) = F.layer.φ hm d (L.dualSlice d i w) := by
  induction d with
  | zero =>
    rw [F.dualLift_zero,LayerMap.into_old]
    rfl
  | succ d ih =>
    rw [dualLift,LayerMap.φ_front,map_sum,F.layer.φ_front]
    apply sum_congr rfl
    intro j _
    rw [contragredient_apply,if_neg (Fin.succ_ne_zero _).symm,sub_zero,slice_succ]
    exact congrArg (M.E j.succ 0) (ih ((L.carried d).component j w))

theorem dualLift_head (w : (L.carried (d+1)).V) :
    M.component 0 (F.dualLift hm (d+1) w) =
    (∑ i, M.E i.succ 0 (M.component 0 (F.dualLift hm d ((L.carried d).component i w)))) -
      F.layer.φ hm d (L.pairCap d w) := by
  rw [pairCap_slices,map_sum,← Finset.sum_sub_distrib,dualLift,LayerMap.φ_front,map_sum]
  apply sum_congr rfl
  intro i _
  rw [contragredient_apply,if_pos rfl,← F.dualLift_old hm i]
  rfl

end HeadMap
end Space
end Upq.Angular
