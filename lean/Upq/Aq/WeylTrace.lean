import Upq.Aq.WeylEquation
import Upq.CompactRoots
import Mathlib.LinearAlgebra.Trace

/-! # Traces of opposite root operators on the weight spaces -/

noncomputable section
open Upq.Angular Finset Equiv
open scoped Classical
namespace Upq.CompactCharacter
variable {n : ℕ}

open LinearMap
variable {V : Space n} {μ : Weight n} (h : V.Rational)

def degree (V : Space n) (a : Weight n) : ℂ := Module.finrank ℂ (V.weight a)

def back (a : Weight n) (i j : Fin n) : Module.End ℂ (V.weight a) :=
  ((V.E j i).comp ((V.E i j).comp (V.weight a).subtype)).codRestrict _
    (fun x ↦ h.pair i j x.property)

def coefficient (a : Weight n) (i j : Fin n) := trace ℂ _ (back h a i j)

theorem cyclic (a : Weight n) (i j : Fin n) :
    coefficient h a i j = coefficient h (a + box i - box j) j i := by
  let b := a + box i - box j
  let f : V.weight a →ₗ[ℂ] V.weight b :=
    ((V.E i j).comp (V.weight a).subtype).codRestrict _ (fun x ↦ h.shift i j x.property)
  let g : V.weight b →ₗ[ℂ] V.weight a :=
    ((V.E j i).comp (V.weight b).subtype).codRestrict _ (fun x ↦ by
      have hx := h.shift j i x.property
      rwa [show b + box j - box i = a by unfold b; abel] at hx)
  exact trace_comp_comm' f g

theorem bracket (a : Weight n) (i j : Fin n) :
    coefficient h a j i - coefficient h a i j = degree V a * ((a i : ℂ) - a j) := by
  have he : back h a j i - back h a i j = ((a i : ℂ) - a j) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change V.E i j (V.E j i x.val) - V.E j i (V.E i j x.val) = ((a i : ℂ) - a j) • x.val
    rw [h.bracket,if_pos rfl,if_pos rfl,x.property i,x.property j,sub_smul]
  rw [coefficient,coefficient,← map_sub,he,map_smul,trace_id,smul_eq_mul,mul_comm]
  rfl

theorem on_diagonal (a : Weight n) (i : Fin n) :
    coefficient h a i i = degree V a * ((a i : ℂ) * a i) := by
  have he : back h a i i = ((a i : ℂ) * a i) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change V.E i i (V.E i i x.val) = ((a i : ℂ) * a i) • x.val
    rw [x.property i,map_smul,x.property i,smul_smul]
  rw [coefficient,he,map_smul,trace_id,smul_eq_mul,mul_comm]
  rfl

theorem total_trace (hs : V.Simple μ) (a : Weight n) :
    ∑ i, ∑ j, coefficient hs.rational a j i = casimirValue μ * degree V a := by
  have he : ∑ i, ∑ j, back hs.rational a j i = casimirValue μ • LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply]
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    exact (V.quadratic_apply x.val).symm.trans (hs.quadratic _)
  unfold coefficient
  simp_rw [← map_sum]
  rw [he,map_smul,trace_id]
  rfl

theorem trace_formula (hs : V.Simple μ) (a : Weight n) :
    degree V a * casimirValue a + 2 * ∑ r ∈ positive n,
      coefficient hs.rational a r.1 r.2 = casimirValue μ * degree V a := by
  let b := coefficient hs.rational a
  have he (i j : Fin n) : b j i =
      (if i = j then b i i else 0) + (if i < j then b j i else 0) +
      (if j < i then b j i else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.ne,h.not_gt]
    · simp
    · simp [h,h.ne',h.not_gt]
  have ht := total_trace hs a
  change (∑ i, ∑ j, b j i) = _ at ht
  conv_lhs at ht => arg 2; ext i; arg 2; ext j; rw [he i j]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] at ht
  rw [sum_comm (f := fun i j ↦ if j < i then b j i else 0)] at ht
  have hp (i j : Fin n) : (if i < j then b j i else 0) =
      (if i < j then b i j else 0) +
      degree V a * (if i < j then (a i : ℂ) - a j else 0) := by
    split
    · exact sub_eq_iff_eq_add'.mp (bracket hs.rational a i j)
    simp
  rw [positive,sum_filter,Fintype.sum_prod_type,casimirValue]
  simp_rw [hp] at ht
  simp only [b,on_diagonal,sum_add_distrib,← mul_sum] at ht
  rw [← ht]
  ring

end Upq.CompactCharacter
