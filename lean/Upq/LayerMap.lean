import Upq.HeadFace
import Upq.CompactKAction

/-! # An equivariant map into a fixed first-coordinate space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

structure LayerMap (L : Space n) (M : Space (n+1)) (b : ℤ) where
  f : L.V →ₗ[ℂ] M.V
  old : ∀ (i j : Fin n) v, M.E i.succ j.succ (f v) = f (L.E i j v)
  first : ∀ v, M.E 0 0 (f v) = (b : ℂ) • f v

def HeadMap.layer (F : HeadMap L M b) : LayerMap L M b := ⟨F.f,F.old,F.first⟩

namespace LayerMap
variable (F : LayerMap L M b)

theorem weight {x : L.V} (hx : x ∈ L.weight η) : F.f x ∈ M.weight (frontWeight η b) := by
  intro i
  induction i using Fin.cases
  · rw [front_zero,F.first]
  · rw [front_old,F.old,hx,map_smul]

def lower : L.Bundle →ₗ[ℂ] M.V :=
  ∑ j : Fin n, M.E j.succ 0 ∘ₗ F.f ∘ₗ L.component j

theorem lower_apply (x : L.Bundle) :
    F.lower x = ∑ j, M.E j.succ 0 (F.f (L.component j x)) := by
  simp only [lower,LinearMap.sum_apply,comp_apply]

variable (hm : M.Rational)
include hm

theorem first_lower (x : L.Bundle) :
    M.E 0 0 (F.lower x) = ((b:ℂ)-1) • F.lower x := by
  rw [lower_apply,map_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  have h := hm.bracket 0 0 i.succ 0 (F.f (L.component i x))
  rw [F.first,map_smul,if_neg (Fin.succ_ne_zero i).symm,if_pos rfl] at h
  rw [sub_eq_iff_eq_add.mp h,sub_smul,one_smul]
  abel

theorem old_lower (k l : Fin n) (x : L.Bundle) :
    M.E k.succ l.succ (F.lower x) = F.lower (L.defining.E k l x) := by
  have h (j : Fin n) (y : L.V) :
      M.E k.succ l.succ (M.E j.succ 0 (F.f y)) =
        (if l = j then M.E k.succ 0 (F.f y) else 0) + M.E j.succ 0 (F.f (L.E k l y)) := by
    simpa only [F.old,Fin.succ_inj,if_neg (Fin.succ_ne_zero k),sub_zero] using
      sub_eq_iff_eq_add.mp (hm.bracket k.succ l.succ j.succ 0 (F.f y))
  rw [lower_apply,lower_apply,map_sum]
  simp only [h,L.defining_apply,map_add,apply_ite F.f,apply_ite (M.E _ _),map_zero,
    sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  exact add_comm _ _

omit hm in
def lowered (h : M.Rational) : LayerMap L.defining M (b-1) where
  f := F.lower
  old := F.old_lower h
  first := fun v ↦ by rw [first_lower F h,Int.cast_sub,Int.cast_one]

end LayerMap
end Upq.Angular.Space
