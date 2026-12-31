import Upq.Aq.LeviDenominator

/-! # Compact and noncompact factors of the Levi denominator -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine
open WeylTensor
variable {α β : Type} {p q : ℕ} (R : α ⊕ Fin q ≃ β) (e : α ≃ Fin p)

/-- Within a block, the first compact factor precedes the second. -/
def priority (i : β) : ℤ :=
  Sum.elim (fun j ↦ -((e j).val:ℤ)) (fun j ↦ -(p:ℤ)-j.val) (R.symm i)

theorem left_priority (i : α) : priority R e (R (.inl i)) = -((e i).val:ℤ) := by
  simp [priority]

theorem right_priority (j : Fin q) : priority R e (R (.inr j)) = -(p:ℤ)-j.val := by
  simp [priority]

theorem priority_chamber (c : β → ℤ) : chamber c (priority R e) (priority R e) := by
  refine ⟨?_,fun _ _ _ h ↦ h⟩
  intro i j hij
  have he := congrArg Prod.snd hij
  obtain ⟨i,rfl⟩ := R.surjective i
  obtain ⟨j,rfl⟩ := R.surjective j
  apply congrArg R
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [left_priority,neg_inj,Int.ofNat_inj,Fin.val_inj,e.injective.eq_iff] at he
      exact congrArg Sum.inl he
    | inr j =>
      simp only [left_priority,right_priority] at he
      omega
  | inr i =>
    cases j with
    | inl j =>
      simp only [left_priority,right_priority] at he
      omega
    | inr j =>
      simp only [right_priority,sub_right_inj,Int.ofNat_inj,Fin.val_inj] at he
      exact congrArg Sum.inr he

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
private theorem upper_parts (i : α) : parts R (basic (R (.inl i))) = (basic i,0) := by
  apply Prod.ext <;> ext j <;> simp [parts,basic]

omit [Fintype α] [Fintype β] [DecidableEq α] in
private theorem lower_parts (j : Fin q) : parts R (basic (R (.inr j))) = (0,basic j) := by
  apply Prod.ext <;> ext i <;> simp [parts,basic]

omit [Fintype α] [Fintype β] [DecidableEq β] in
private theorem across (i : α) (j : Fin q) :
    (-basic i,basic j) = negative (i,j) := by
  apply Prod.ext <;> ext k <;> simp [basic,negative,apply_ite Neg.neg]

theorem compact_mixed (c : β → ℤ) :
    leviProduct R c (priority R e) =
    compact (fun i ↦ c (R (.inl i))) (fun j ↦ c (R (.inr j))) e *
      mixed (internal (fun i ↦ c (R (.inl i))) (fun j ↦ c (R (.inr j)))) := by
  have he (f : β → Formal α q) :
      (∏ i, f i) = (∏ i, f (R (.inl i))) * (∏ j, f (R (.inr j))) :=
    (R.prod_comp f).symm.trans (Fintype.prod_sum_type _)
  have h₁ (i : α) (j : Fin q) : -(p:ℤ) - j.val < -((e i).val:ℤ) := by omega
  have h₂ (i : α) (j : Fin q) : ¬ -((e i).val:ℤ) < -(p:ℤ) - j.val := (h₁ i j).not_ge ∘ le_of_lt
  simp only [leviProduct,he,prod_mul_distrib,left_priority,right_priority,neg_lt_neg_iff,
    Int.ofNat_lt,Fin.lt_def,sub_lt_sub_iff_left,h₁,h₂,true_and,false_and,if_false,
    prod_const_one,one_mul,map_sub,upper_parts,lower_parts,across,Prod.mk_sub_mk,sub_zero,zero_sub,
    sub_self,compact,prod_filter,Fintype.prod_prod_type,mixed,internal,monomial,factor]
  ring

end Upq.Aq.Pf.Refine
end
