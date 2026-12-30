import Upq.OmitOpposition
import Upq.OppositionAdjoint
import Upq.RadialBlocks

/-! # The sum of marked Casimirs and its adjoint for the old form -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {M : Space (n+1)} {η : Weight (n+1)} {j : Fin (n+1)}

def markedSum (M : Space (n+1)) (η : Weight (n+1)) (j : Fin (n+1)) : Module.End ℂ M.V :=
  M.rowContraction j ∘ₗ M.rowExpansion j +
    ((∑ i : Fin n, min 0 (η j - η (j.succAbove i)) : ℤ):ℂ) • 1

variable (hm : M.Rational)
include hm

theorem marked_root {v : M.V} (hv : v ∈ M.weight η) (i j : Fin (n+1)) :
    M.casimir η j i v =
      M.E i j (M.E j i v) + ((min 0 (η j - η i):ℤ):ℂ) • v := by
  rcases le_total (η i) (η j) with h|h
  · rw [hm.casimir_of_le h,Module.End.mul_apply,min_eq_left (sub_nonneg.mpr h),
      Int.cast_zero,zero_smul,add_zero]
  · rw [hm.casimir_of_ge h hv,sub_eq_iff_eq_add.mp (hm.bracket j i i j v),
      if_pos rfl,if_pos rfl,hv j,hv i,min_eq_right (sub_nonpos.mpr h),Int.cast_sub,sub_smul]
    exact add_comm _ _

theorem marked_sum {v : M.V} (hv : v ∈ M.weight η) (j : Fin (n+1)) :
    M.markedSum η j v = ∑ i, M.casimir η j (j.succAbove i) v := by
  rw [markedSum,LinearMap.add_apply,comp_apply,contraction_apply,
    LinearMap.smul_apply,Module.End.one_apply,Int.cast_sum,Finset.sum_smul]
  simp only [marked_root hm hv,sum_add_distrib]
  rfl

theorem marked_pair (η : Weight (n+1)) (j : Fin (n+1)) :
    (M.markedSum η j).IsSymmetric := by
  intro v w
  simp only [markedSum,LinearMap.add_apply,comp_apply,LinearMap.smul_apply,Module.End.one_apply,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,map_intCast,row_pair hm]
  rw [← inner_conj_symm v (M.rowContraction j (M.rowExpansion j w)),row_pair hm,
    inner_conj_symm]

theorem marked_old (A : Order n) (η : Weight (n+1)) (j : Fin (n+1)) (v : M.V) :
    A.H (M.omitAt j) (M.markedSum η j v) =
      M.markedSum η j (A.H (M.omitAt j) v) := by
  simp only [markedSum,LinearMap.add_apply,comp_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_add,map_smul,old_contraction A j hm,old_expansion A j hm]

end Upq.Angular.Space
