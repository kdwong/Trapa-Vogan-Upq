import SharedGK.Modules.Basic

/-! The triangular matrix and its trace functional on a balanced unitary block. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The sum of the diagonal coefficients after evaluation on the split Borel. -/
def total : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

/-- Triangular part common to the two consecutive noncompact actions. -/
def triangular (x : ι → ℝ) : Module.End ℝ (ι → ℝ) where
  toFun v i := x i * v i - ∑ j with j < i, v j
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, sum_add_distrib]
    ring
  map_smul' a u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    ring

def delta (x : ι → ℝ) (s : ℝ) : ℝ := ∏ i, (s - x i)

def numerator (x : ι → ℝ) (s : ℝ) : ℝ := ∏ i, (s - x i - 1)

/-- The row of cofactors obtained by solving the triangular equations
against the sum of the coordinates. -/
def row (x : ι → ℝ) (s : ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, (∏ j with j < i, (s - x j)) *
    (∏ j with i < j, (s - x j - 1)) * v i
  map_add' u v := by simp [mul_add,sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

theorem row_one (x : ι → ℝ) (s : ℝ) :
    row x s 1 = delta x s - numerator x s := by
  have h := prod_add_ordered univ (fun i ↦ s - x i - 1) (fun _ ↦ (1 : ℝ))
  simp only [sub_add_cancel,one_mul] at h
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, mul_one, delta, numerator]
  rw [h,add_sub_cancel_left]

private theorem triangular_sum (x v : ι → ℝ) (s : ℝ) (S : Finset ι) :
    (∑ i ∈ S, (∏ j ∈ S with j < i, (s - x j)) *
        (∏ j ∈ S with i < j, (s - x j - 1)) *
        ((s - x i) * v i + ∑ j ∈ S with j < i, v j)) =
      (∏ i ∈ S, (s - x i)) * ∑ i ∈ S, v i := by
  refine Finset.induction_on_max S (by simp) ?_
  intro a T ha ih
  have hn : a ∉ T := fun h ↦ lt_irrefl a (ha a h)
  rw [sum_insert hn, prod_insert hn, sum_insert hn]
  rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem ha,
    filter_insert, if_neg (lt_irrefl a),
    filter_false_of_mem (s := T) (p := fun i ↦ a < i) (fun i hi ↦ (ha i hi).not_gt),
    prod_empty]
  have h :
      (∑ i ∈ T, (∏ j ∈ insert a T with j < i, (s - x j)) *
          (∏ j ∈ insert a T with i < j, (s - x j - 1)) *
          ((s - x i) * v i + ∑ j ∈ insert a T with j < i, v j)) =
        (s - x a - 1) * ((∏ i ∈ T, (s - x i)) * ∑ i ∈ T, v i) := by
    rw [← ih,mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [filter_insert,if_neg (ha i hi).not_gt,filter_insert,if_pos (ha i hi),
      prod_insert (fun h ↦ hn (mem_filter.mp h).1)]
    ring
  rw [h]
  ring

theorem row_identity (x v : ι → ℝ) (s : ℝ) :
    row x s (s • v - triangular x v) = delta x s * total v := by
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk]
  refine Eq.trans ?_ (triangular_sum x v s univ)
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, triangular,
    LinearMap.coe_mk,AddHom.coe_mk]
  ring

end BalancedTrace

end ClassicalFPP
