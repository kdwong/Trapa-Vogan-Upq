import Upq.ConeCoupling
import Upq.ConeNumbers

/-! # The compact Casimir on a column of noncompact root vectors -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open Upq.Compact.Split
variable {X : Fin (d+1) → Fin (d+1) → End ℂ V} {B : Metric V}
  {S T : Submodule ℂ V} {m z a : ℂ}


variable {Y : Fin (d+1) → End ℂ V} {v : Fin (d+1) → V}

/-- The noncompact column transforms by the defining representation. -/
def Column (X : Fin (d+1) → Fin (d+1) → End ℂ V)
    (Y : Fin (d+1) → End ℂ V) : Prop :=
  ∀ i j k x, X i j (Y k x) = Y k (X i j x) + if j = k then Y i x else 0

def collect (Y : Fin (d+1) → End ℂ V) : (Fin (d+1) → V) →ₗ[ℂ] V :=
  ∑ i, (Y i).comp (LinearMap.proj i)

theorem collect_apply (v : Fin (d+1) → V) : collect Y v = ∑ i, Y i (v i) := by
  simp only [collect,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]

namespace Column
variable (hy : Column X Y)
include hy

theorem trace (k : Fin (d+1)) (x : V) :
    tr X (Y k x) = Y k (tr X x) + Y k x := by
  simp only [tr_apply,hy _ _ _ _,map_sum,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

private theorem two (i j k : Fin (d+1)) (x : V) :
    X i j (X j i (Y k x)) = Y k (X i j (X j i x)) +
    (if j = k then Y i (X j i x) else 0) +
    (if i = k then Y j (X i j x) + Y i x else 0) := by
  rw [hy,map_add,hy,apply_ite (X i j),map_zero,hy,if_pos rfl]

theorem quadratic (k : Fin (d+1)) (x : V) :
    quad X (Y k x) = Y k (quad X x) +
      ((d:ℂ)+1) • Y k x + (2:ℂ) • ∑ j, Y j (X k j x) := by
  simp only [quad_apply,hy.two,map_sum,sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ if i = k then Y j (X i j x) + Y i x else 0)]
  simp only [sum_ite_eq',mem_univ,if_true,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,two_smul,← Nat.cast_succ,Nat.cast_smul_eq_nsmul]
  abel

variable (h : Scalar X S m z) (hv : ∀ i, v i ∈ S)
include h hv

theorem trace_collect : tr X (collect Y v) = (m+1) • collect Y v := by
  simp only [collect_apply,map_sum,hy.trace,fun i ↦ (h _ (hv i)).1,
    map_smul,sum_add_distrib,← Finset.smul_sum,add_smul,one_smul]

theorem quad_collect (ha : coupled X v = a • v) :
    quad X (collect Y v) = next d z a • collect Y v := by
  have he : (∑ i, ∑ j, Y j (X i j (v i))) = a • collect Y v := by
    rw [sum_comm]
    simp only [← map_sum,← coupled_apply,ha,Pi.smul_apply,map_smul,← Finset.smul_sum,
      collect_apply]
  simp only [collect_apply,map_sum,hy.quadratic,fun i ↦ (h _ (hv i)).2,
    map_smul,sum_add_distrib,← Finset.smul_sum]
  rw [he,← collect_apply,next,show z + d + 1 = z + ((d:ℂ)+1) by ring,
    add_smul (z + ((d:ℂ)+1)),add_smul z,mul_smul]

end Column
end Upq.Angular.Cone
end
