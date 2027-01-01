import Upq.GridWeights
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Taylor coefficients of a quadratic exponential -/

noncomputable section
open Finset MvPolynomial
namespace Upq.Oscillator.Gaussian
variable {ι : Type} [Fintype ι] (S : Matrix ι ι ℂ)

def quadratic : MvPolynomial ι ℂ :=
  C (2:ℂ)⁻¹ * ∑ i, ∑ j, C (S i j) * (X i * X j)

def expansion (d : ℕ) : MvPolynomial ι ℂ :=
  ∑ k ∈ range (d+1), C (k.factorial:ℂ)⁻¹ * quadratic S ^ k

theorem homogeneous : (quadratic S).IsHomogeneous 2 := by
  refine (isHomogeneous_C ι (2:ℂ)⁻¹).mul (IsHomogeneous.sum _ _ 2 fun i _ ↦
    IsHomogeneous.sum _ _ 2 fun j _ ↦ ?_)
  exact (isHomogeneous_C ι (S i j)).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j))

theorem derivative [DecidableEq ι] (h : S.IsSymm) (a : ι) :
    pderiv a (quadratic S) = ∑ j, C (S a j) * X j := by
  have h₁ (i j : ι) :
      pderiv a (C (S i j) * (X i * X j)) =
        (if j = a then C (S a i) * X i else 0) +
        (if i = a then C (S a j) * X j else 0) := by
    have he (i : ι) : S i a = S a i := h.apply a i
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      simp [hi,hj,Derivation.leibniz,mul_add,he]
  simp only [quadratic,Derivation.leibniz,pderiv_C,smul_eq_mul,map_sum,h₁,mul_zero,
    add_zero,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  rw [Finset.sum_comm (s := univ) (t := univ)]
  simp only [Finset.sum_ite_eq',mem_univ,if_true]
  rw [← two_mul,← mul_assoc,← map_ofNat C 2,← map_mul,inv_mul_cancel₀ (by norm_num),
    map_one,one_mul]

theorem next (d : ℕ) : expansion S (d+1) =
    expansion S d + C ((d+1).factorial:ℂ)⁻¹ * quadratic S ^ (d+1) := sum_range_succ _ _

theorem stable {k : ι →₀ ℕ} {d : ℕ} (hd : k.degree ≤ d) :
    coeff k (expansion S d) = coeff k (expansion S k.degree) := by
  induction d,hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    rw [next,coeff_add,ih,coeff_C_mul,((homogeneous S).pow _).coeff_eq_zero (by omega),
      mul_zero,add_zero]

theorem expansion_deriv (d : ℕ) (i : ι) :
    pderiv i (expansion S (d+1)) = pderiv i (quadratic S) * expansion S d := by
  unfold expansion
  rw [map_sum,sum_range_succ',mul_sum]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,map_one,pow_zero,mul_one,
    Derivation.map_one_eq_zero,add_zero]
  refine sum_congr rfl fun k _ ↦ ?_
  have hc : (((k+1).factorial:ℂ))⁻¹ * (k+1:ℂ) = (k.factorial:ℂ)⁻¹ := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k),mul_one]
  rw [Derivation.leibniz,pderiv_C,smul_zero,add_zero,Derivation.leibniz_pow,
    Nat.add_sub_cancel,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    ← mul_assoc,← map_one C,← map_natCast C,← map_add,← map_mul,hc]
  ring

end Upq.Oscillator.Gaussian
end
