import Upq.GaussianSeries

/-! # The recurrence for derivatives of the Gaussian kernel -/

noncomputable section
open Finset MvPolynomial
namespace Upq.Oscillator.Gaussian
variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)

def weight (k : ι →₀ ℕ) : ℂ := ∏ i, ((k i).factorial:ℂ)

def moment (k : ι →₀ ℕ) : ℂ := weight k * coeff k (expansion S k.degree)

theorem weight_succ (k : ι →₀ ℕ) (i : ι) :
    weight (k + Finsupp.single i 1) = (k i + 1 : ℂ) * weight k := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j ↦ ((k j).factorial:ℂ))
    (mem_univ i),← mul_assoc]
  congr 1
  · simp [Nat.factorial_succ]
  · exact prod_congr rfl fun j hj ↦ by simp [Finsupp.single_eq_of_ne (mem_erase.mp hj).1]

omit [DecidableEq ι] in
theorem start : moment S 0 = 1 := by
  simp [moment,weight,expansion]

omit [Fintype ι] [DecidableEq ι] in
theorem reduce (k : ι →₀ ℕ) (i : ι) (hi : k i ≠ 0) :
    k - Finsupp.single i 1 + Finsupp.single i 1 = k :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))

omit [Fintype ι] [DecidableEq ι] in
theorem drop_degree (k : ι →₀ ℕ) (i : ι) (hi : k i ≠ 0) :
    (k - Finsupp.single i 1).degree + 1 = k.degree := by
  simpa only [map_add,Finsupp.degree_single] using congrArg Finsupp.degree (reduce k i hi)

theorem recurrence (h : S.IsSymm) (k : ι →₀ ℕ) (i : ι) :
    moment S (k + Finsupp.single i 1) =
      ∑ j, S i j * (k j:ℂ) * moment S (k - Finsupp.single j 1) := by
  rw [moment,weight_succ,map_add,Finsupp.degree_single,mul_comm (k i + 1 : ℂ),
    mul_assoc,mul_comm (k i + 1 : ℂ),← coeff_pderiv,expansion_deriv,
    derivative S h,sum_mul,coeff_sum,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc,coeff_C_mul,coeff_X_mul']
  simp only [Finsupp.mem_support_iff]
  by_cases hj : k j ≠ 0
  · have hw := weight_succ (k - Finsupp.single j 1 : ι →₀ ℕ) j
    rw [reduce k j hj] at hw
    have hn : ((k - Finsupp.single j 1 : ι →₀ ℕ) j:ℂ) + 1 = k j := by
      exact_mod_cast (by simpa using DFunLike.congr_fun (reduce k j hj) j :
        (k - Finsupp.single j 1 : ι →₀ ℕ) j + 1 = k j)
    have hd : (k - Finsupp.single j 1).degree ≤ k.degree :=
      (Nat.le_succ _).trans (drop_degree k j hj).le
    rw [if_pos hj,stable S hd,hw,hn,moment]
    ring
  · simp [not_ne_iff.mp hj]

end Upq.Oscillator.Gaussian
end
