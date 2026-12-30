import SharedGK.Modules.Basic

/-! The commutator of a matrix unit with a polynomial in the matrix of generators. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

def comm (a b : R) := a*b - b*a

/-- Transformation under the matrix units of $\mathfrak{gl}_n$. -/
def Covariant (E P : Matrix I I R) : Prop :=
  ∀ i j k l, comm (E i j) (P k l) =
    (if j = k then P i l else 0) - (if i = l then P k j else 0)

theorem comm_mul (a b c : R) :
    comm a (b*c) = comm a b * c + b * comm a c := by
  unfold comm
  noncomm_ring

theorem mul_commutator (a b c : R) :
    comm (a*b) c = a * comm b c + comm a c * b := by
  unfold comm
  noncomm_ring

theorem comm_sum {J : Type} (s : Finset J) (a : R) (f : J → R) :
    comm a (∑ j ∈ s, f j) = ∑ j ∈ s, comm a (f j) := by
  simp only [comm,mul_sum,sum_mul,sum_sub_distrib]

theorem sum_commutator {J : Type} (s : Finset J) (f : J → R) (a : R) :
    comm (∑ j ∈ s, f j) a = ∑ j ∈ s, comm (f j) a := by
  simp only [comm,mul_sum,sum_mul,sum_sub_distrib]

variable {E P Q : Matrix I I R}

theorem Covariant.add (hp : Covariant E P) (hq : Covariant E Q) :
    Covariant E (P+Q) := by
  intro i j k l
  have h (x y z : R) : comm x (y+z) = comm x y + comm x z := by unfold comm; noncomm_ring
  simp only [Matrix.add_apply,h,hp i j,hq i j]
  split_ifs <;> abel

theorem Covariant.mul (hp : Covariant E P) (hq : Covariant E Q) :
    Covariant E (P*Q) := by
  intro i j k l
  rw [Matrix.mul_apply,comm_sum]
  simp only [comm_mul,hp i j,hq i j,sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  by_cases h : j = k <;> by_cases g : i = l <;> simp [h,g] <;> abel

variable [Algebra ℝ R]

theorem scalar_covariant (E : Matrix I I R) (r : ℝ) :
    Covariant E (algebraMap ℝ (Matrix I I R) r) := by
  intro i j k l
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_ite,smul_zero,comm,ite_mul,mul_ite,
    smul_mul_assoc,mul_smul_comm,mul_one,one_mul,mul_zero,zero_mul]
  split_ifs <;> abel <;> grind

theorem Covariant.polynomial (h : Covariant E E) (p : ℝ[X]) :
    Covariant E (aeval E p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => rw [pow_zero,mul_one,aeval_C]; exact scalar_covariant E c
    | succ n ih =>
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
      exact ih.mul h

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
