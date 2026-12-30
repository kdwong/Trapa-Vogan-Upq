import Upq.UpperLift

/-! # The lowering map at the original first coordinate -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}


theorem lower_insert (M : Space (n+1)) (i : Fin n) (a : Indices d n) (y : M.V) :
    M.defining.lowerWord a (M.insertAt i.succ y) =
      M.insertAt i.succ (M.lowerWord a y) := by
  induction d with
  | zero => simp [lowerWord]
  | succ d ih =>
    rw [← Fin.cons_self_tail a,lower_cons,lower_cons,Module.End.mul_apply,Module.End.mul_apply,
      ih,M.insert_action,if_neg (Fin.succ_ne_zero _).symm,add_zero]

theorem LayerMap.into_insert (F : L.LayerMap M b) (i : Fin n) (v : L.V) :
    F.into (L.insertAt i v) = M.insertAt i.succ (F.f v) := by
  apply M.bundle_ext
  intro j
  cases j using Fin.cases with
  | zero => rw [F.into_zero,M.insert_apply,if_neg (Fin.succ_ne_zero _)]
  | succ j => simp only [into_old,insert_apply,Fin.succ_inj,apply_ite F.f,map_zero]

namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

theorem tail_rebase (w : (L.power (d+1)).V) :
    F.layer.next.φ hm.defining d (L.rebase d w) = F.tailLift hm d w := by
  refine elementary_maps (L := L) (d := d+1)
    (f := F.layer.next.φ hm.defining d ∘ₗ L.rebase d) (g := F.tailLift hm d) ?_ w
  intro a v
  rw [comp_apply,F.tail_elementary,← Fin.cons_self_tail a,L.rebase_elementary,
    LayerMap.φ_elementary,show F.layer.next.f = F.layer.into from rfl,
    LayerMap.into_insert,lower_insert,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem derived_lift (w : (L.power (d+1)).V) :
    (F.derived hm).layer.φ hm.defining d (L.rebase d w) = M.K b (F.tailLift hm d w) := by
  rw [← F.tail_rebase]
  exact (F.layer.next.φ_map (F.derived hm).layer hm.defining hm.defining (M.K b)
    (fun i y ↦ (K_equivariant hm b i.succ 0 y).symm) (fun _ ↦ rfl) d _).symm

theorem K_tail_zero (w : (L.power (d+1)).V) :
    M.component 0 (M.K b (F.tailLift hm d w)) = -F.layer.φ hm (d+1) w := by
  rw [← F.derived_lift,F.derived_φ,LayerMap.φ_next]

theorem K_tail_old (c : ℤ) (i : Fin n) (w : (L.power (d+1)).V) :
    M.component i.succ (M.K c (F.tailLift hm d w)) =
      M.component i.succ (F.tailLift hm d ((L.power d).K c w)) := by
  rw [F.tail_old,M.K_apply,map_sub,map_smul,Order.casimir_apply,Fin.sum_univ_succ,
    F.tail_zero,map_zero,zero_add,F.tail_old,K_apply,map_sub,map_smul,Order.casimir_apply,
    map_sub,map_smul,map_sum]
  simp only [F.tail_old,F.layer.φ_old]

end HeadMap
end Upq.Angular.Space
