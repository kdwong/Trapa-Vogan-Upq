import AlgebraicFPP.SpectralReturnCoefficient

/-! Covariance of polynomial entries and invariance of partial traces. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

variable [Algebra ℝ R] {E P : Matrix I I R}

theorem Covariant.substitution (h : Covariant E P) (p : ℝ[X]) :
    Covariant E (aeval P p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => rw [pow_zero,mul_one,aeval_C]; exact scalar_covariant E c
    | succ n ih =>
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
      exact ih.mul h

theorem Covariant.trace_commutes (h : Covariant E P) (p : ℝ[X]) (S : Finset I)
    (a b : I) (hs : a ∈ S ↔ b ∈ S) :
    E a b * principalTrace P S p = principalTrace P S p * E a b := by
  rw [← sub_eq_zero]
  change comm _ (∑ i ∈ S, aeval P p i i) = 0
  rw [comm_sum]
  simp only [h.substitution p a b,sum_sub_distrib,sum_ite_eq,hs,sub_self]

/-- The grading acts on a matrix entry by the difference of the
grades of its two indices. -/
def Graded (H : R) (l : I → ℝ) (E : Matrix I I R) : Prop :=
  ∀ i j, comm H (E i j) = (l i - l j) • E i j

variable {H : R} {l : I → ℝ}

theorem Graded.add (h : Graded H l E) (h' : Graded H l P) : Graded H l (E+P) := by
  intro i j
  have e (x y : R) : comm H (x+y) = comm H x + comm H y := by
    simp only [comm,mul_add,add_mul]; abel
  rw [Matrix.add_apply,e,h i j,h' i j,smul_add]

theorem Graded.mul (h : Graded H l E) (h' : Graded H l P) : Graded H l (E*P) := by
  intro i j
  rw [Matrix.mul_apply,comm_sum,Finset.smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [comm_mul,h i k,h' k j,smul_mul_assoc,mul_smul_comm,← add_smul,
    sub_add_sub_cancel]

theorem graded_scalar (H : R) (l : I → ℝ) (c : ℝ) :
    Graded H l (c • (1 : Matrix I I R)) := by
  intro i j
  rw [Matrix.smul_apply,Matrix.one_apply]
  by_cases e : i = j
  · simp [e,comm,mul_smul_comm,smul_mul_assoc]
  simp [e,comm]

theorem Graded.polynomial (h : Graded H l E) (p : ℝ[X]) :
    Graded H l (aeval E p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      rw [pow_zero,mul_one,aeval_C,Algebra.algebraMap_eq_smul_one]
      exact graded_scalar _ _ _
    | succ n ih =>
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
      exact ih.mul h

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
