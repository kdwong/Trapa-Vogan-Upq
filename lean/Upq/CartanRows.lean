import Upq.CartanPull

/-! # Orthogonality of the signed rows -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

theorem sign_matrix :
    (unitarySignatureMatrix p q).submatrix finSumFinEquiv finSumFinEquiv =
      diagonal (sign (p := p) (q := q)) := by
  rw [parts_signature]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply,diagonal_apply,sign]
  split <;> simp_all

theorem rows (g : RealGroup p q) (k l : Index p q) :
    ∑ i, sign i * conj (parts g k i) * parts g l i = if k = l then sign k else 0 := by
  let J := diagonal (sign (p := p) (q := q))
  have hj : J * J = 1 := by simp [J,diagonal_mul_diagonal,sign_sq,diagonal_one]
  have h := parts_unitary g
  rw [sign_matrix] at h
  have hg : (J * ((parts g)ᴴ * J)) * parts g = 1 := by rw [Matrix.mul_assoc,h]; exact hj
  have hr := congrArg (· * J) (mul_eq_one_comm.mp hg)
  simp only [Matrix.mul_assoc,Matrix.one_mul,hj,Matrix.mul_one] at hr
  have he := congrFun (congrFun hr l) k
  rw [Matrix.mul_apply] at he
  simp only [J,diagonal_mul,Matrix.conjTranspose_apply,diagonal_apply] at he
  rw [← show (if l = k then sign l else 0) = (if k = l then sign k else 0) by
    by_cases h : k = l <;> simp [h,Ne.symm]]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i _
  change sign i * conj (parts g k i) * parts g l i =
    parts g l i * (sign i * conj (parts g k i))
  ring

theorem contract_rows (g : RealGroup p q) (z : Index p q → Index p q → ℂ) :
    (∑ i, sign i * ∑ k, conj (parts g k i) * ∑ l, parts g l i * z k l)
      = ∑ k, sign k * z k k := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  simp_rw [← mul_assoc,← sum_mul,rows]
  simp [ite_mul]

end Upq.Cartan
end
