import Upq.PeelVanishing
import Upq.EndpointBlocks
import Upq.SingularRadical

/-! # The kernel of the auxiliary form and the longer opposition form -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Space

theorem LayerMap.φ_transfer (F : L.LayerMap M b) (hm : M.Rational) (w : (L.power (d+1)).V) :
    F.φ hm (d+1) (L.transferSum d w) = (d+1:ℂ) • F.φ hm (d+1) w := by
  rw [transferSum_apply,map_add,map_sum]
  simp only [F.φ_shuffle hm,sum_const,card_univ,Fintype.card_fin,add_smul,
    Nat.cast_smul_eq_nsmul,one_smul]
  exact add_comm _ _

end Space
namespace Order
variable {k : Fin (n+1)}
    (ha : A.Presents D) (hh : ∀ i, A.γ i ≤ x.γ)
    (hp : (A.prepend x k).Presents (x ::ₘ D)) (hl : L.Rational) (hm : M.Rational)
    (F : L.HeadFace M b) (hf : b = x.γ + d)
    (hD : Opposition.positive D) (hP : Opposition.polynomial D (x.v+1))
include ha hh hp hl hm F hf hD hP

theorem upper_radical {w : (L.power (d+1)).V} (hw : A.twoZeros L x.v d w) :
    A.returning M.defining x.u x.v (A.labelsFrom k)
      (F.toHeadMap.upper.layer.φ hm.defining (d+1) w) = 0 := by
  have he := singular_zero ha hh hp hl hm.defining F.toHeadMap.upper (d := d+1)
    (by omega) hD hP (transfer_weight ha hl hD hP hw.1) hw.2.2.2
  rw [LayerMap.φ_transfer,map_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (Fusion.rank_ne d)

theorem tail_radical {w : (L.power (d+1)).V} (hw : A.twoZeros L x.v d w) :
    A.returning M.defining x.u x.v (A.labelsFrom k)
      ((A.prepend x 0).P M x.v (F.toHeadMap.tailLift hm d w)) = 0 := by
  obtain ⟨y,hy,he,hz⟩ := F.shifted_preimage hl hm hw.2.1 hw.2.2.1
  have hy' := shorter_vanish ha hl hD hP hy hz
  have hr : A.H (L.defining.power d) (A.fused L.defining (x.v+1:ℤ) 1 d (L.rebase d y)) = 0 := by
    rw [rebase,peel_opposition hl hl.defining _ (fun _ _ _ ↦ rfl),hz,map_zero]
  have hi := singular_zero ha hh hp hl.defining hm.defining (F.toHeadMap.derived hm)
    hf hD hP (rebase_symmetric hy) hr
  rw [endpoint_decomposition F.toHeadMap hm hf,← he,← F.toHeadMap.lift_sum hm,map_add,
    map_smul,upper_radical ha hh hp hl hm F hf hD hP hw,smul_zero,zero_add,map_add,
    upper_radical ha hh hp hl hm F hf hD hP hy',hi,zero_add]

end Order
end Upq.Angular
