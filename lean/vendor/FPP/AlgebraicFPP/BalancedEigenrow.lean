import AlgebraicFPP.BalancedTriangular

/-! The cofactor row on a triangular eigenspace, including repeated exponents. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- At a diagonal value the cofactor row evaluates an eigenvector
without any assumption that the diagonal value is simple. -/
theorem row_eigen (x v : ι → ℝ) (i : ι) (hv : triangular x v = x i • v) :
    row x (x i) v = (∏ j ∈ univ.erase i, (x i - x j)) * total v := by
  let f := fun s : ℝ ↦ row x s v
  let g := fun s : ℝ ↦ (∏ j ∈ univ.erase i, (s - x j)) * total v
  have hf : Continuous f := by
    simp only [f, row, LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  suffices f = g from congrFun this (x i)
  refine Continuous.ext_on (dense_compl_singleton (x i)) hf hg ?_
  intro s hs
  have h := row_identity x v s
  rw [hv, ← sub_smul,map_smul,smul_eq_mul,delta,
    ← mul_prod_erase _ _ (mem_univ i),mul_assoc] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr (show s ≠ x i from hs)) h

theorem triangular_left_kernel (x v : ι → ℝ) (s : ℝ)
    (hd : delta x s ≠ 0) (hv : triangular x v = s • v) : v = 0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter (fun j ↦ v j ≠ 0)) id
    ⟨a,mem_filter.mpr ⟨mem_univ a,ha⟩⟩
  have hz : ∑ j with j < i, v j = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    by_contra h
    exact (not_lt_of_ge (hmin j (mem_filter.mpr ⟨mem_univ j,h⟩))) (mem_filter.mp hj).2
  have e : x i * v i - (∑ j with j < i, v j) = s * v i := congrFun hv i
  rw [hz,sub_zero] at e
  have he := mul_right_cancel₀ (mem_filter.mp hi).2 e
  exact hd (prod_eq_zero (mem_univ i) (sub_eq_zero.mpr he.symm))

theorem triangular_right_kernel (x v : ι → ℝ) (s : ℝ)
    (hn : numerator x s ≠ 0) (hv : triangular x v = s • v) (ht : total v = 0) : v = 0 := by
  by_contra hne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  obtain ⟨i,hi,hmax⟩ := exists_max_image (univ.filter (fun j ↦ v j ≠ 0)) id
    ⟨a,mem_filter.mpr ⟨mem_univ a,ha⟩⟩
  have he : ∑ j ∈ univ.filter (fun j ↦ ¬ j < i), v j = v i := by
    refine sum_eq_single i (fun j hj hji ↦ ?_) ?_
    · by_contra h
      exact hji (le_antisymm (hmax j (mem_filter.mpr ⟨mem_univ j,h⟩))
        (not_lt.mp (mem_filter.mp hj).2))
    · exact fun h ↦ False.elim (h (mem_filter.mpr ⟨mem_univ i,lt_irrefl _⟩))
  have e := sum_filter_add_sum_filter_not univ (fun j ↦ j < i) v
  rw [he,show ∑ j, v j = 0 from ht] at e
  have h : x i * v i - (∑ j with j < i, v j) = s * v i := congrFun hv i
  have hz : (s - x i - 1) * v i = 0 := by linarith only [e,h]
  exact hn (prod_eq_zero (mem_univ i) ((mul_eq_zero.mp hz).resolve_right
    (mem_filter.mp hi).2))

end BalancedTrace

end ClassicalFPP
