import AlgebraicFPP.SpectralMatrixCovariance

/-! Two matrix contractions of the covariance identity. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

variable {E P Q : Matrix I I R}

theorem left_commutator (hq : Covariant E Q) (P : Matrix I I R) (i j k l : I) :
    comm ((E*P) i j) (Q k l) =
      (∑ r, E i r * comm (P r j) (Q k l)) +
        Q i l * P k j - (if i = l then (Q*P) k j else 0) := by
  rw [Matrix.mul_apply,sum_commutator]
  simp only [mul_commutator,hq i,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true]
  rw [Matrix.mul_apply]
  by_cases h : i = l <;> simp [h] <;> abel

theorem middle_product (hp : Covariant E P) (Q : Matrix I I R) (i j k l : I) :
    (∑ r, E i r * (P k j * Q r l)) =
      P k j * (E*Q) i l + P i j * Q k l -
        (if i = j then (P*Q) k l else 0) := by
  have h (r) : E i r * (P k j * Q r l) =
      P k j * (E i r * Q r l) +
        (if r = k then P i j * Q r l else 0) -
        (if i = j then P k r * Q r l else 0) := by
    have he : E i r * P k j = comm (E i r) (P k j) + P k j * E i r := by
      rw [comm,sub_add_cancel]
    rw [← mul_assoc,he,hp i r,add_mul,sub_mul,ite_mul,ite_mul,zero_mul,mul_assoc]
    abel
  simp only [h,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum]
  by_cases he : i = j <;> simp [he]

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
