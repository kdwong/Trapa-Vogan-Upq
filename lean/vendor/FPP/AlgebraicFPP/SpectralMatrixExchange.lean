import AlgebraicFPP.SpectralMatrixCommutator

/-! The quadratic commutation relation for two polynomials in the matrix of generators. -/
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

/-- The commutation relation in which one copy of $E$ is moved
from the first argument to the second. -/
def Relation (E P Q : Matrix I I R) : Prop :=
  ∀ i j k l, comm ((E*P) i j) (Q k l) - comm (P i j) ((E*Q) k l) =
    P k j * Q i l - Q k j * P i l

theorem Relation.next (he : Covariant E E) (hp : Covariant E P) (hq : Covariant E Q)
    (h₁ : E*Q = Q*E) (h₂ : P*Q = Q*P) (h : Relation E P Q) :
    Relation E (E*P) Q := by
  intro i j k l
  rw [left_commutator hq,left_commutator (he.mul hq)]
  have hs := congrArg (fun X : Matrix I I R ↦ X k j)
    (show Q * (E*P) = E*Q*P by rw [← mul_assoc,h₁])
  have ht : (∑ r, E i r * comm ((E*P) r j) (Q k l)) -
      (∑ r, E i r * comm (P r j) ((E*Q) k l)) =
      (∑ r, E i r * (P k j * Q r l)) - (∑ r, E i r * (Q k j * P r l)) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun r _ ↦ by rw [← mul_sub,h r j k l,mul_sub]
  rw [middle_product hp,middle_product hq,h₂] at ht
  change (Q * (E*P)) k j = (E*Q*P) k j at hs
  rw [hs]
  have hx : (∑ r, E i r * comm ((E*P) r j) (Q k l)) -
      (∑ r, E i r * comm (P r j) ((E*Q) k l)) =
      P k j * (E*Q) i l - Q k j * (E*P) i l + (P i j * Q k l - Q i j * P k l) := by
    rw [ht]
    abel
  rw [← h k j i l] at hx
  rw [eq_add_of_sub_eq hx]
  simp only [comm]
  abel

variable [Algebra ℝ R]

theorem Relation.constant (hq : Covariant E Q) (c : ℝ) :
    Relation E (algebraMap ℝ (Matrix I I R) c) Q := by
  intro i j k l
  rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]
  have hc : comm (c • E i j) (Q k l) = c • comm (E i j) (Q k l) := by
    rw [comm,smul_mul_assoc,mul_smul_comm,comm,smul_sub]
  rw [Matrix.smul_apply,hc,hq i j]
  simp only [Matrix.smul_apply,Matrix.one_apply,comm,smul_mul_assoc,mul_smul_comm,
    smul_sub,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  simp only [@eq_comm I k j]
  split_ifs <;> simp

theorem Relation.add {P' : Matrix I I R} (h : Relation E P Q) (h' : Relation E P' Q) :
    Relation E (P+P') Q := by
  intro i j k l
  have e := h i j k l
  have e' := h' i j k l
  simp only [mul_add,Matrix.add_apply,comm,add_mul] at e e' ⊢
  calc
    _ = (comm ((E*P) i j) (Q k l) - comm (P i j) ((E*Q) k l)) +
        (comm ((E*P') i j) (Q k l) - comm (P' i j) ((E*Q) k l)) := by
      simp only [comm]
      abel
    _ = _ := by rw [h i j k l,h' i j k l]; abel

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
