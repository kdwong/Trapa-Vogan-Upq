import Upq.Vacuum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The Cartan density of a real unitary group -/

noncomputable section
open MeasureTheory Finset Real Filter Topology
open scoped NNReal ENNReal
namespace Upq.Cartan
variable {d h r s : ℕ} {t : Cartan d}

def radius (t : Cartan d) : ℝ := ∑ i, |t i|

/-- Each unordered pair of coordinates appears twice. The remaining
restricted roots have multiplicities 2h and 1, where h is the difference
of the two ranks. -/
def jacobian (h : ℕ) (t : Cartan d) : ℝ :=
  ∏ i, |sinh (2*t i)| * |sinh (t i)|^(2*h) *
    ∏ j ∈ univ.erase i, |sinh (t i - t j)| * |sinh (t i + t j)|

theorem jacobian_nonneg (h : ℕ) (t : Cartan d) : 0 ≤ jacobian h t := by
  unfold jacobian
  positivity

theorem jacobian_continuous (h : ℕ) : Continuous (jacobian (d := d) h) := by
  unfold jacobian
  fun_prop

theorem sinh_bound (x : ℝ) : |sinh x| ≤ exp |x| := by
  rw [Real.abs_sinh,Real.sinh_eq]
  linarith [exp_pos |x|,exp_pos (-|x|)]

private theorem pair (x y : ℝ) :
    |sinh (x-y)| * |sinh (x+y)| ≤ exp (2*|x|+2*|y|) := by
  refine le_trans (mul_le_mul (sinh_bound _) (sinh_bound _) (abs_nonneg _) (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  linarith [abs_sub x y,abs_add_le x y]

private theorem row (h : ℕ) (t : Cartan d) (i : Fin d) :
    |sinh (2*t i)| * |sinh (t i)|^(2*h) *
      (∏ j ∈ univ.erase i, |sinh (t i-t j)| * |sinh (t i+t j)|) ≤
    exp ((2*(h:ℝ)+2*d-2)*|t i| + 2*radius t) := by
  refine le_trans (mul_le_mul
    (mul_le_mul (sinh_bound (2*t i))
      (pow_le_pow_left₀ (abs_nonneg _) (sinh_bound (t i)) (2*h)) (by positivity) (by positivity))
    (prod_le_prod (fun _ _ ↦ by positivity) (fun j _ ↦ pair (t i) (t j)))
    (by positivity) (by positivity)) ?_
  rw [← exp_nat_mul,← exp_add,← exp_sum,← exp_add,exp_le_exp,
    sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sum_erase_eq_sub (mem_univ i),card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,Nat.cast_sub (by have := i.isLt; omega : 1 ≤ d),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold radius
  push_cast
  exact le_of_eq (by ring)

theorem jacobian_bound (h : ℕ) (t : Cartan d) :
    jacobian h t ≤ exp (2*(2*(d:ℝ)+h-1)*radius t) := by
  unfold jacobian
  refine le_trans (prod_le_prod (fun _ _ ↦ by positivity) (fun i _ ↦ row h t i)) ?_
  rw [← exp_sum,exp_le_exp,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold radius
  exact le_of_eq (by ring)

end Upq.Cartan
end
