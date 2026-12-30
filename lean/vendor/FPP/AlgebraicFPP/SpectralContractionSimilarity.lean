import AlgebraicFPP.SpectralRowSimilarity
import AlgebraicFPP.SpectralCompactCovariance

/-! Basis independence of the return transition. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]
variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Matrix J I R} {B : Matrix I J R}

variable {S T : Finset I} {S' T' : Finset J}

theorem Respects.product {M : Matrix I I R} (ht : Respects A T T')
    (hba : B*A = 1) (N : Matrix I I R) :
    (A*M*B) * MatrixUnit.project T' (A*N*B) = A * (M * MatrixUnit.project T N) * B := by
  have e : MatrixUnit.project T' (A*N*B) = A * MatrixUnit.project T N * B := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    ext i j
    rw [project_apply,ht.project,Matrix.mul_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply,Matrix.mul_apply]
    by_cases hk : k ∈ T <;> simp [project_apply,hk]
  rw [e]
  have hc : A*M*B*A = A*M := by rw [Matrix.mul_assoc,hba,Matrix.mul_one]
  simp only [← Matrix.mul_assoc,hc]

theorem contraction_eq (E : Matrix I I R) [Algebra ℝ R] (S T : Finset I) (p q : ℝ[X]) :
    contraction E S T p q = ∑ i ∈ S, (aeval E p * project T (aeval E q)) i i := by
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply,project_apply,mul_ite,mul_zero,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]

variable [Algebra ℝ R]

theorem contraction_similarity (hab : A*B = 1) (hba : B*A = 1)
    (ha : ∀ j i r, A j i * r = r * A j i)
    (hs : Respects A S S') (ht : Respects A T T') (E : Matrix I I R) (p q : ℝ[X]) :
    contraction (A*E*B) S' T' p q = contraction E S T p q := by
  rw [contraction_eq,contraction_eq,aeval_similarity hab hba,aeval_similarity hab hba,
    ht.product hba,Matrix.mul_assoc A,hs.trace ha,Matrix.mul_assoc _ B,hba,Matrix.mul_one]

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
