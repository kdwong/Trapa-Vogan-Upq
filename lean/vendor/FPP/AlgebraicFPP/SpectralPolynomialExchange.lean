import AlgebraicFPP.SpectralMatrixExchange

/-! The exchange formula for real polynomials over a noncommutative algebra. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

variable [Algebra ℝ R] {E : Matrix I I R}

theorem polynomial_commute (E : Matrix I I R) (p q : ℝ[X]) :
    aeval E p * aeval E q = aeval E q * aeval E p := by
  rw [← map_mul,← map_mul,mul_comm p]

theorem polynomial_exchange (he : Covariant E E) (p q : ℝ[X]) :
    Relation E (aeval E p) (aeval E q) := by
  have hq := he.polynomial q
  have h : E * aeval E q = aeval E q * E := by
    simpa only [aeval_X] using polynomial_commute E X q
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add]; exact hp.add hr
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      rw [pow_zero,mul_one,aeval_C]
      exact Relation.constant hq c
    | succ n ih =>
      rw [pow_succ',mul_left_comm (C c),map_mul,aeval_X]
      exact ih.next he (he.polynomial _) hq h (polynomial_commute E _ q)

/-- The identity used in the trace calculation for two distinct
diagonal blocks. -/
theorem exchange_entries (he : Covariant E E) (p q : ℝ[X]) (i j : I) :
    comm (aeval E (X*p) i j) (aeval E q j i) -
        comm (aeval E p i j) (aeval E (X*q) j i) =
      aeval E p j j * aeval E q i i - aeval E q j j * aeval E p i i := by
  rw [map_mul,map_mul,aeval_X]
  exact polynomial_exchange he p q i j j i

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
