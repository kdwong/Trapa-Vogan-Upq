import Upq.TailLift
import Upq.DualTriangles

/-! # The highest face after tensoring with the dual defining representation -/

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

def dualHead : L.contragredient.HeadMap M.contragredient b where
  f := F.layer.into
  old i j v := by
    apply M.bundle_ext
    intro k
    cases k using Fin.cases with
    | zero =>
      rw [contragredient_apply,LayerMap.into_zero,if_neg (Fin.succ_ne_zero _),map_zero,sub_zero,
        LayerMap.into_zero]
    | succ k =>
      rw [contragredient_apply,LayerMap.into_old,LayerMap.into_old,LayerMap.into_old,
        contragredient_apply,map_sub,apply_ite F.layer.f,map_zero,F.layer.old]
      simp only [Fin.succ_inj]
  first v := by
    apply M.bundle_ext
    intro k
    rw [contragredient_apply,map_smul]
    cases k using Fin.cases with
    | zero => rw [LayerMap.into_zero,if_pos rfl,map_zero,sub_zero,smul_zero]
    | succ k => rw [LayerMap.into_old,if_neg (Fin.succ_ne_zero _).symm,sub_zero,F.layer.first]
  cross i v := by
    apply M.bundle_ext
    intro k
    rw [contragredient_apply,LayerMap.into_zero,ite_self,sub_zero,map_zero]
    cases k using Fin.cases with
    | zero => rw [LayerMap.into_zero,map_zero]
    | succ k =>
      rw [LayerMap.into_old]
      exact F.cross _ _

def dualLift (d : ℕ) : (L.contragredient.power d).V →ₗ[ℂ] M.Bundle :=
  F.dualHead.layer.φ hm.contragredient d

theorem dualLift_zero (v : L.Bundle) :
    F.dualLift hm 0 v = F.layer.into v := rfl

end HeadMap
end Space
end Upq.Angular
