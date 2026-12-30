import Upq.LastLift
import Upq.DualLiftWeight

/-! # Surjectivity of the lowering map at the required weight -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space

theorem HeadFace.last_preimage (F : L.HeadFace M b) (hl : L.Simple δ)
    (hm : M.Simple (frontWeight δ b)) {v : M.Bundle}
    (hv : v ∈ M.contragredient.weight (frontWeight γ (b-↑(d+1:ℕ)))) :
    ∃ p ∈ L.symWeight d γ, ∃ q ∈ L.contragredient.symWeight (d+1) γ,
      F.toHeadMap.lastLift hm.rational d p q = v := by
  obtain ⟨q,hq,he⟩ := F.oldLift_preimage hl hm hv
  have ht := (M.contragredient_weight _ _).mp hv 0
  rw [← front_step,show b-↑(d+1:ℕ)+1 = b-d by omega] at ht
  obtain ⟨r,hr,hr'⟩ := F.sym_preimage hl hm ht
  refine ⟨r+L.removePair d q,Submodule.add_mem _ hr (L.remove_mem hq),q,hq,
    M.separate 0 ?_ ?_⟩
  · rw [F.toHeadMap.lastLift_new _ _ hq.2,add_sub_cancel_right,hr']
  · rw [F.toHeadMap.lastLift_old,he]

theorem dual_first_weight {y : M.V} (hy : y ∈ M.weight (frontWeight γ (b+1))) :
    M.insertAt 0 y ∈ M.contragredient.weight (frontWeight γ b) := by
  apply (M.contragredient_weight _ _).mpr
  intro i
  rw [insert_apply]
  split
  · rename_i hi
    subst i
    rw [← front_step]
    exact hy
  · exact Submodule.zero_mem _

namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

theorem dualLift_weight {q : (L.carried d).V} (hq : q ∈ (L.carried d).weight γ) :
    F.dualLift hm d q ∈ M.contragredient.weight (frontWeight γ (b-d)) :=
  F.dualHead.layer.φ_weight hm.contragredient hq

theorem lastLift_weight {p : (L.power d).V} {q : (L.carried (d+1)).V}
    (hp : p ∈ L.symWeight d γ) (hq : q ∈ L.contragredient.symWeight (d+1) γ) :
    F.lastLift hm d p q ∈ M.contragredient.weight (frontWeight γ (b-↑(d+1:ℕ))) := by
  refine Submodule.add_mem _ (dual_first_weight ?_) (F.dualLift_weight hm hq.1)
  rw [show b-↑(d+1:ℕ)+1 = b-d by omega]
  exact F.layer.φ_weight hm hp.1

end HeadMap
end Space
end Upq.Angular
