import AlgebraicFPP.SpectralReturnCoefficient

/-! Change of basis preserving a specified partial trace. -/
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

/-- The change of basis respects the indicated subspaces and their
complements. -/
def Respects (A : Matrix J I R) (S : Finset I) (T : Finset J) : Prop :=
  ∀ j i, A j i ≠ 0 → (j ∈ T ↔ i ∈ S)

theorem Respects.project {S : Finset I} {T : Finset J} (h : Respects A S T)
    {K : Type} (M : Matrix I K R) (j : J) (k : K) :
    (if j ∈ T then (A*M) j k else 0) =
      ∑ i, A j i * (if i ∈ S then M i k else 0) := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ T
  · rw [if_pos hj]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases he : A j i = 0
    · rw [he,zero_mul,zero_mul]
    rw [if_pos ((h j i he).mp hj)]
  rw [if_neg hj]
  symm
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases he : A j i = 0
  · rw [he,zero_mul]
  rw [if_neg (fun e ↦ hj ((h j i he).mpr e)),mul_zero]

theorem Respects.trace {S : Finset I} {T : Finset J} (h : Respects A S T)
    (hc : ∀ j i r, A j i * r = r * A j i)
    (M : Matrix I J R) :
    (∑ j ∈ T, (A*M) j j) = ∑ i ∈ S, (M*A) i i := by
  have ht (U : Type) [Fintype U] [DecidableEq U] (F : Finset U) (g : U → R) :
      (∑ i ∈ F, g i) = ∑ i, if i ∈ F then g i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [ht J T,ht I S]
  simp only [h.project M]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [if_pos hi,Matrix.mul_apply,hc]
  simp [hi]

variable [Algebra ℝ R]

theorem aeval_similarity (hab : A*B = 1) (hba : B*A = 1) (M : Matrix I I R)
    (p : ℝ[X]) : aeval (A*M*B) p = A * aeval M p * B := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,Matrix.mul_add,Matrix.add_mul]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      simp only [pow_zero,mul_one,Matrix.mul_one,aeval_C,Algebra.algebraMap_eq_smul_one,
        Matrix.mul_smul,Matrix.smul_mul,hab]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,map_mul (aeval (A*M*B)) _ X,map_mul (aeval M) _ X,
        aeval_X,aeval_X,ih]
      simp only [← Matrix.mul_assoc,show ∀ X : Matrix J I R, X * B * A = X by
        intro X; rw [Matrix.mul_assoc,hba,Matrix.mul_one]]

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
