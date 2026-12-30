import Upq.LayerMap

/-! # The lowering map in Lemma 11.2 for one additional row -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}
namespace HeadFace
variable (F : HeadFace L M b)

def lower : L.Bundle →ₗ[ℂ] M.V :=
  F.toHeadMap.layer.lower

theorem lower_apply (x : L.Bundle) :
    F.lower x = ∑ j, M.E j.succ 0 (F.f (L.component j x)) :=
  F.toHeadMap.layer.lower_apply x

variable (hm : M.Rational)
include hm

theorem cross_lower (i : Fin n) (x : L.Bundle) :
    M.E 0 i.succ (F.lower x) = F.f (L.component i (L.K b x)) := by
  have h (j : Fin n) (y : L.V) :
      M.E 0 i.succ (M.E j.succ 0 (F.f y)) =
        (if i = j then (b:ℂ) • F.f y else 0) - F.f (L.E j i y) := by
    simpa only [F.cross,map_zero,sub_zero,Fin.succ_inj,F.first,if_true,F.old] using
      hm.bracket 0 i.succ j.succ 0 (F.f y)
  rw [lower_apply,map_sum,K_apply,map_sub,map_smul,Order.casimir_apply]
  simp only [h,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,map_sub,map_smul,map_sum]

theorem first_lower (x : L.Bundle) :
    M.E 0 0 (F.lower x) = ((b:ℂ)-1) • F.lower x :=
  F.toHeadMap.layer.first_lower hm x

theorem old_lower (k l : Fin n) (x : L.Bundle) :
    M.E k.succ l.succ (F.lower x) = F.lower (L.defining.E k l x) :=
  F.toHeadMap.layer.old_lower hm k l x

end HeadFace
end Upq.Angular.Space
