import Upq.Aq.WeylDenominator
import Upq.Aq.Virtual
import Mathlib.Algebra.Order.Rearrangement

/-! # The Weyl denominator of a standard Levi subgroup -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.CompactCharacter
open Angular Aq Aq.Pf
variable {n : ℕ} (b : Weight n)

private def grade (x : Weight n) : ℤ := ∑ i, b i * x i

private theorem grade_shift (hb : Antitone b) (σ : Perm (Fin n)) :
    grade b (shift σ) = 0 ↔ ∀ i, b (σ i) = b i := by
  have hm : StrictMono (positions n) := fun _ _ h ↦ Int.ofNat_lt.mpr h
  have ha : Antivary b (positions n) := fun _ _ h ↦ hb (hm.lt_iff_lt.mp h).le
  simp only [grade,shift,Pi.sub_apply,Function.comp_apply,mul_sub,sum_sub_distrib,sub_eq_zero]
  constructor
  · intro he
    have hv := (ha.sum_mul_eq_sum_mul_comp_perm_iff (σ := σ)).mp he.symm
    have ht : Antitone (b ∘ σ.symm) := by
      intro i j hij
      rcases hij.eq_or_lt with rfl|h
      · exact le_rfl
      exact hv (i := σ.symm i) (j := σ.symm j) (by simpa using hm h)
    have ht' := domRow.exact ht
    rw [enum_comp,domRow.exact hb] at ht'
    intro i
    simpa using congrFun ht' (σ i)
  intro h
  refine (Equiv.sum_comp σ (fun i ↦ b i * positions n i)).symm.trans ?_
  simp_rw [h]

private def degreeZero : Polynomial n →+ Polynomial n :=
  diagonal fun x ↦ if grade b x = 0 then 1 else 0

private theorem degreeZero_product (hb : Antitone b) (S : Finset (Fin n × Fin n))
    (hs : S ⊆ positive n) (x : Weight n) (hx : grade b x ≤ 0) :
    degreeZero b (exp x * ∏ a ∈ S, factor a) =
      if grade b x = 0 then
        exp x * ∏ a ∈ S, (if b a.1 = b a.2 then factor a else 1)
      else 0 := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [prod_empty,prod_empty,mul_one,degreeZero,exp,diagonal_single]
    split <;> simp
  | @insert a S ha ih =>
    have hj := hb ((mem_filter.mp (hs (mem_insert_self a S))).2.le)
    have hs' := (subset_insert a S).trans hs
    have hr : grade b (x + (Angular.box a.2 - Angular.box a.1)) = grade b x + (b a.2 - b a.1) := by
      simp [grade,Angular.box,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    rw [prod_insert ha,prod_insert ha,← mul_assoc,factor,mul_sub,mul_one,← exp_add,sub_mul,
      map_sub,ih hs' x hx,ih hs' _ (by omega),hr]
    by_cases he : b a.1 = b a.2
    · rw [if_pos he,he,sub_self,add_zero]
      split
      · rw [← mul_assoc,mul_sub,mul_one,← exp_add,sub_mul]
      · rw [sub_zero]
    rw [if_neg he,if_neg (show grade b x + (b a.2 - b a.1) ≠ 0 by omega),sub_zero,one_mul]

/-- The degree-zero terms for the grading b give the alternant over
the permutations preserving the Levi factors. -/
theorem levi_denominator (hb : Antitone b) :
    (∏ a ∈ positive n, (if b a.1 = b a.2 then factor a else 1)) =
    ∑ σ : Perm (Fin n), if ∀ i, b (σ i) = b i then
      AddMonoidAlgebra.single (shift σ) ((σ.sign:ℤ):ℂ) else 0 := by
  have hz : grade b 0 = 0 := by simp [grade]
  have h := degreeZero_product b hb (positive n) (Subset.refl _) 0 hz.le
  rw [exp_zero,one_mul,if_pos hz,one_mul,← denominator,denominator_sum,map_sum] at h
  rw [← h]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [degreeZero,diagonal_single,grade_shift b hb]
  split <;> simp

end Upq.CompactCharacter
end
