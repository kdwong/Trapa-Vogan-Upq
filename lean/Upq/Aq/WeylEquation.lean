import Upq.Aq.WeylDenominator

/-! # The Casimir equation after multiplication by the Weyl denominator -/

noncomputable section
open Upq.Angular Finset Equiv
open scoped Classical
namespace Upq.CompactCharacter
variable {n : ℕ}

theorem deriv_one (i : Fin n) : deriv i 1 = 0 := by
  rw [← exp_zero,exp,deriv,diagonal_single]
  simp

theorem deriv_factor (i : Fin n) (a : Fin n × Fin n) :
    deriv i (factor a) =
      (if i = a.1 then exp (box a.2 - box a.1) else 0) -
      (if i = a.2 then exp (box a.2 - box a.1) else 0) := by
  rw [factor,map_sub,deriv_one,zero_sub,exp,deriv,diagonal_single]
  simp only [Pi.sub_apply,box]
  split_ifs <;> simp

/-- The two traces of the opposite products of root vectors are related
by a shift of weight. Their difference is the trace of the commutator. -/
structure TraceRelations (F : Polynomial n) (B : Fin n → Fin n → Polynomial n) (c : ℂ) : Prop where
  cyclic : ∀ i j, B i j = exp (box j - box i) * B j i
  bracket : ∀ i j, B j i - B i j = deriv i F - deriv j F
  quadratic : laplace n F + 2 * (∑ a ∈ positive n, B a.1 a.2) = c • F

namespace TraceRelations
variable {F : Polynomial n} {B : Fin n → Fin n → Polynomial n} {c : ℂ}
  (h : TraceRelations F B c)
include h

theorem single_root (a : Fin n × Fin n) :
    ∑ i, deriv i (factor a) * deriv i F = factor a * B a.1 a.2 := by
  simp only [deriv_factor,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
  rw [← mul_sub,← h.bracket,mul_sub,← h.cyclic,factor,sub_mul,one_mul]

theorem roots (S : Finset (Fin n × Fin n)) :
    ∑ i, deriv i (∏ a ∈ S, factor a) * deriv i F =
      (∏ a ∈ S, factor a) * ∑ a ∈ S, B a.1 a.2 := by
  induction S using Finset.induction_on with
  | empty => simp [deriv_one]
  | @insert a S ha ih =>
    rw [prod_insert ha,sum_insert ha]
    simp_rw [product,add_mul]
    rw [sum_add_distrib]
    simp_rw [mul_right_comm (deriv _ (factor a)) (∏ x ∈ S, factor x),
      mul_assoc (factor a),← sum_mul,← mul_sum]
    rw [h.single_root,ih]
    ring

theorem eigen :
    laplace n (denominator n * F) = c • (denominator n * F) := by
  rw [laplace_product,laplace_denominator,zero_mul,zero_add,denominator,h.roots,
    ← mul_smul_comm,← h.quadratic]
  ring

end TraceRelations

/-- Projection onto the Casimir eigenspace of a specified scalar. -/
def select (n : ℕ) (c : ℂ) := diagonal (n := n)
  fun a ↦ if casimirValue a = c then 1 else 0

theorem select_eigen {c : ℂ} {F : Polynomial n} (h : laplace n F = c • F) :
    select n c F = F := by
  let f (a : Weight n) := if casimirValue a = c then (0:ℂ) else (casimirValue a - c)⁻¹
  have hx (P : Polynomial n) :
      diagonal f (laplace n P - c • P) = P - select n c P := by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add,smul_add,add_sub_add_comm,map_add,hx,hy,map_add,add_sub_add_comm]
    | single a x =>
      rw [laplace,diagonal_single,AddMonoidAlgebra.smul_single,smul_eq_mul,map_sub,diagonal_single,
        diagonal_single,select,diagonal_single]
      by_cases ha : casimirValue a = c
      · simp [ha,f]
      rw [show f a = _ from if_neg ha,if_neg ha]
      have he : x * casimirValue a * (casimirValue a - c)⁻¹ =
          x + c * x * (casimirValue a - c)⁻¹ := by
        have := sub_ne_zero.mpr ha
        field_simp
        ring
      rw [he,AddMonoidAlgebra.single_add,add_sub_cancel_right,mul_zero,AddMonoidAlgebra.single_zero,sub_zero]
  exact (sub_eq_zero.mp ((hx F).symm.trans (by rw [h,sub_self,map_zero]))).symm

end Upq.CompactCharacter
