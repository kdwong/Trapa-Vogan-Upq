import Upq.TailLift
import Upq.OneMore

/-! # The lowering map from the first coordinate one step higher -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)


theorem upper_φ (w : (L.power (d+1)).V) :
    F.upper.layer.φ hm.defining (d+1) w =
      M.insertAt 0 (F.layer.φ hm (d+1) w) + F.tailLift hm d (L.transferSum d w) := by
  refine elementary_maps (L := L) (d := d+1) (f := F.upper.layer.φ hm.defining (d+1))
    (g := M.insertAt 0 ∘ₗ F.layer.φ hm (d+1) + F.tailLift hm d ∘ₗ L.transferSum d) ?_ w
  intro a v
  rw [LinearMap.add_apply,comp_apply,comp_apply,LayerMap.φ_elementary,LayerMap.φ_elementary,
    show F.upper.layer.f v = M.insertAt 0 (F.f v) from rfl,lower_extra hm,
    transferSum_apply,map_add,map_sum,Fin.sum_univ_succ,F.tail_elementary]
  apply congrArg (_ + ·)
  rw [swap_self,Equiv.coe_refl,Function.comp_id]
  apply congrArg (_ + ·)
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [L.shuffle_elementary,swap_inv,F.tail_elementary,Function.comp_apply,swap_apply_left]

theorem upper_K (w : (L.power d).V) :
    M.K b (F.upper.layer.φ hm.defining d w) = 0 := by
  let G : L.LayerMap M.defining (b+1) := ⟨0,by simp,by simp⟩
  have he := F.upper.layer.φ_map G hm.defining hm.defining (M.K b)
    (fun i v ↦ (K_equivariant hm b i.succ 0 v).symm) (fun v ↦ F.K_top v) d w
  rw [he]
  refine elementary_maps (L := L) (d := d) (f := G.φ hm.defining d) (g := 0) ?_ w
  intro a v
  rw [LayerMap.φ_elementary,show G.f v = 0 from rfl,map_zero]
  rfl

end HeadMap
end Upq.Angular.Space
