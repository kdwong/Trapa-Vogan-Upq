import Upq.Triangles
import Upq.CompactRoots

/-! # All triangular operators preserve the total weight -/

noncomputable section
namespace Upq.Angular.Order
open LinearMap
variable {n : ℕ} {L : Space n} (A : Order n) (h : L.Rational)
  {v : L.Bundle} {γ : Weight n}

include h

theorem term_weight (i j : Fin n) (hv : v ∈ L.defining.weight γ) :
    L.E j i (L.component j v) ∈ L.weight (γ-box i) := by
  simpa using h.shift j i ((L.defining_weight _ _).mp hv j)

theorem below_weight (hv : v ∈ L.defining.weight γ) :
    A.below L v ∈ L.defining.weight γ := by
  apply (L.defining_weight _ _).mpr
  intro i
  rw [below_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ((L.defining_weight _ _).mp hv i)) ?_
  apply Submodule.sum_mem
  intro j _
  split
  · exact term_weight h i j hv
  · exact Submodule.zero_mem _

theorem above_weight (hv : v ∈ L.defining.weight γ) :
    A.above L v ∈ L.defining.weight γ := by
  apply (L.defining_weight _ _).mpr
  intro i
  rw [above_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ((L.defining_weight _ _).mp hv i)) ?_
  apply Submodule.sum_mem
  intro j _
  split
  · exact term_weight h i j hv
  · exact Submodule.zero_mem _

theorem T_weight (z : ℝ) (hv : v ∈ L.defining.weight γ) :
    A.T L z v ∈ L.defining.weight γ := by
  rw [T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (A.above_weight h hv)

theorem U_weight (z : ℝ) (hv : v ∈ L.defining.weight γ) :
    A.U L z v ∈ L.defining.weight γ := by
  rw [U,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (A.below_weight h hv)

theorem P_weight (z : ℝ) (hv : v ∈ L.defining.weight γ) :
    A.P L z v ∈ L.defining.weight γ := A.U_weight h z (A.T_weight h z hv)

end Upq.Angular.Order
