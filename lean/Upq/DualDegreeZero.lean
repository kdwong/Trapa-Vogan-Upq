import Upq.LastPreimage
import Upq.TopComponent

/-! # The dual polynomial at the highest face -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

theorem dualLift_degree_zero (A : Order n) (x : Row) (z : ℝ) (v : L.Bundle) :
    (A.prepend x 0).Q M z (F.dualLift hm 0 v) = F.dualLift hm 0 (A.Q L z v) := by
  have h := A.dual_blocks M x z (F.dualLift hm 0 v)
  have hz : M.raiseFromTail (M.remainder 0 (F.dualLift hm 0 v)) = 0 := by
    rw [raiseFromTail_apply]
    apply sum_eq_zero
    intro i _
    rw [remainder_apply,Fin.zero_succAbove,F.dualLift_zero,LayerMap.into_old]
    exact F.cross _ _
  dsimp only at h
  rw [hz,show M.component 0 (F.dualLift hm 0 v) = 0 from F.layer.into_zero _,
    smul_zero,add_zero,smul_zero,map_zero,zero_add] at h
  apply M.separate 0
  · rw [h.1,F.dualLift_zero,LayerMap.into_zero]
  · rw [h.2]
    exact F.oldLift_Q hm A z (d := 0) v

end HeadMap

theorem zero_at_bound (hm : M.Simple (frontWeight δ b)) {w : M.Bundle}
    (hw : w ∈ M.contragredient.weight (frontWeight γ b)) : M.component 0 w = 0 := by
  by_contra hn
  have he := (M.contragredient_weight _ _).mp hw 0
  rw [← front_step] at he
  have h := hm.zero_bound he hn
  rw [front_zero,front_zero] at h
  omega

theorem HeadFace.degree_zero_preimage (F : L.HeadFace M b) (hl : L.Simple δ)
    (hm : M.Simple (frontWeight δ b)) {w : M.Bundle}
    (hw : w ∈ M.contragredient.weight (frontWeight γ b)) :
    ∃ v ∈ L.contragredient.weight γ, F.toHeadMap.dualLift hm.rational 0 v = w := by
  have ht : w ∈ M.contragredient.weight (frontWeight γ (b-↑(0:ℕ))) := by simpa
  obtain ⟨v,hv,he⟩ := F.oldLift_preimage hl hm (d := 0) ht
  refine ⟨v,hv.1,M.separate 0 ?_ he⟩
  rw [F.toHeadMap.dualLift_zero,LayerMap.into_zero,zero_at_bound hm hw]

end Space
end Upq.Angular
