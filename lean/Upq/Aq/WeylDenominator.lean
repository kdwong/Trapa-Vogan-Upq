import Upq.Aq.WeylCasimir
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.Perm.Sign

/-! # The Weyl denominator in the group algebra of integral weights -/

noncomputable section
open Upq.Angular Finset Equiv
open scoped Classical
namespace Upq.CompactCharacter
variable {n : ℕ}

def positive (n : ℕ) := univ.filter (fun a : Fin n × Fin n ↦ a.1 < a.2)

def factor (a : Fin n × Fin n) := 1 - exp (box a.2 - box a.1)

def denominator (n : ℕ) : Polynomial n := ∏ a ∈ positive n, factor a

theorem prod_exp {ι : Type} (s : Finset ι) (f : ι → Weight n) :
    ∏ i ∈ s, exp (f i) = exp (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [exp_zero]
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,exp_add]

def inverse (i : Fin n) := exp (-box i)

theorem coordinate_product (f : Fin n → Fin n) :
    (∏ i, inverse i ^ (f i).val) = exp (-(positions n ∘ f)) := by
  have hp (i : Fin n) (m : ℕ) : inverse i ^ m = exp (m • (-box i)) := by
    induction m with
    | zero => simp [exp_zero]
    | succ k ih => rw [pow_succ,ih,succ_nsmul,exp_add]; rfl
  simp_rw [hp]
  rw [prod_exp]
  congr 1
  funext i
  simp [Finset.sum_apply,box,positions]

theorem coordinate_differences :
    Matrix.det (Matrix.vandermonde (inverse (n := n))) =
      denominator n * exp (-(positions n)) := by
  have he (i j : Fin n) : inverse j - inverse i = factor (i,j) * inverse j := by
    simp only [factor,inverse,sub_mul,one_mul,← exp_add]
    rw [show (box j - box i) + -box j = -box i by abel]
  rw [Matrix.det_vandermonde]
  simp_rw [he,prod_mul_distrib]
  congr 1
  · rw [denominator,positive,prod_filter,Fintype.prod_prod_type]
    exact prod_congr rfl fun i _ ↦ by
      rw [← prod_filter]
      congr
      ext
      simp
  have hr (i : Fin n) : Ioi i = univ.filter (i < ·) := by ext; simp
  have hl (j : Fin n) : Iio j = univ.filter (· < j) := by ext; simp
  simp_rw [hr,prod_filter]
  rw [prod_comm]
  simp_rw [← prod_filter,← hl,prod_const,Fin.card_Iio]
  exact coordinate_product id

theorem sign_mul (σ : Perm (Fin n)) (a : Weight n) :
    ((σ.sign : ℤ) : Polynomial n) * exp a =
      AddMonoidAlgebra.single a ((σ.sign : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h,exp]

theorem denominator_sum (n : ℕ) :
    denominator n = ∑ σ : Perm (Fin n),
      AddMonoidAlgebra.single (shift σ) ((σ.sign : ℤ) : ℂ) := by
  have h : denominator n =
      (Matrix.vandermonde (inverse (n := n))).transpose.det * exp (positions n) := by
    rw [Matrix.det_transpose,coordinate_differences,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  rw [h,Matrix.det_apply',sum_mul]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply,coordinate_product,mul_assoc,← exp_add]
  rw [add_comm,← sub_eq_add_neg,sign_mul]
  rfl

theorem laplace_denominator (n : ℕ) : laplace n (denominator n) = 0 := by
  rw [denominator_sum,map_sum]
  refine sum_eq_zero fun σ _ ↦ ?_
  have h : casimirValue (shift σ) = 0 := by
    simpa [casimirValue] using casimir_shift 0 σ
  rw [laplace,diagonal_single,h,mul_zero,AddMonoidAlgebra.single_zero]

end Upq.CompactCharacter
