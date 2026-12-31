import Upq.Aq.LeviCompact

/-! # The ordinary highest weight and the shift in the two compact rows -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine
open WeylTensor
variable {α β : Type} {p q : ℕ} (R : α ⊕ Fin q ≃ β) (v : β → Cell) (e : α ≃ Fin p)
variable [Fintype α] [Fintype β]

private theorem split_card (S : β → Prop) [DecidablePred S] :
    (univ.filter S).card = (univ.filter fun i ↦ S (R (.inl i))).card +
      (univ.filter fun j ↦ S (R (.inr j))).card := by
  simp only [card_filter]
  rw [← R.sum_comp (fun k ↦ if S k then (1:ℕ) else 0),Fintype.sum_sum_type]

local notation "U" => aboveSlots R v
local notation "D" => belowSlots R v
local notation "c" => (Prod.fst ∘ v)
local notation "r" => priority R e

private theorem upper_shift (he : ∀ i j, e i ≤ e j → U i ≤ U j) (i : α) :
    chamberShift (-c) r (R (.inl i)) =
      (p:ℤ)+q-1-((e i).val + (univ.filter fun j ↦ D j < U i).card : ℕ) := by
  have hu (k : α) : U i < U k ∨ U k = U i ∧ (e i).val < (e k).val ↔ e i < e k := by
    constructor
    · rintro (h|h)
      · exact lt_of_not_ge (fun l ↦ h.not_ge (he k i l))
      exact h.2
    intro h
    exact (he i k h.le).eq_or_lt.elim (fun h' ↦ .inr ⟨h'.symm,h⟩) Or.inl
  have hd (j : Fin q) : U i < D j ∨ D j = U i ∧ -(p:ℤ)-j.val < -((e i).val:ℤ) ↔ ¬ D j < U i := by
    omega
  have hc : (univ.filter fun k ↦ e i < e k).card = p - 1 - (e i).val := by
    rw [card_filter,Equiv.sum_comp e (fun k ↦ if e i < k then (1:ℕ) else 0),← card_filter,
      show (univ.filter fun k ↦ e i < k) = Ioi (e i) by ext; simp,Fin.card_Ioi]
  have ht := card_filter_add_card_filter_not (s := univ) (fun j ↦ D j < U i)
  rw [card_univ,Fintype.card_fin] at ht
  rw [chamberShift,split_card R]
  simp only [Pi.neg_apply,Function.comp_apply,neg_lt_neg_iff,neg_inj,left_priority,right_priority,
    Int.ofNat_lt,← aboveSlots.eq_1,← belowSlots.eq_1,hu,hd,hc]
  omega

private theorem lower_shift (ha : Monotone D) (j : Fin q) :
    chamberShift (-c) r (R (.inr j)) =
      (p:ℤ)+q-1-(j.val + (univ.filter fun i ↦ U i ≤ D j).card : ℕ) := by
  have hd (l : Fin q) : D j < D l ∨ D l = D j ∧ j.val < l.val ↔ j < l := by
    constructor
    · rintro (h|h)
      · exact lt_of_not_ge (fun a ↦ h.not_ge (ha a))
      exact h.2
    intro h
    exact (ha h.le).eq_or_lt.elim (fun h' ↦ .inr ⟨h'.symm,h⟩) Or.inl
  have hu (i : α) : D j < U i ∨ U i = D j ∧ -((e i).val:ℤ) < -(p:ℤ)-j.val ↔ ¬ U i ≤ D j := by
    omega
  have ht := card_filter_add_card_filter_not (s := univ) (fun i ↦ U i ≤ D j)
  rw [card_univ,Fintype.card_congr e,Fintype.card_fin] at ht
  rw [chamberShift,split_card R]
  simp only [Pi.neg_apply,Function.comp_apply,neg_lt_neg_iff,neg_inj,left_priority,right_priority,
    sub_lt_sub_iff_left,Int.ofNat_lt,← aboveSlots.eq_1,← belowSlots.eq_1,hu,hd,
    show (univ.filter fun l ↦ j < l) = Ioi j by ext; simp,Fin.card_Ioi]
  omega

theorem ordinary_eq (ha : Monotone D) (he : ∀ i j, e i ≤ e j → U i ≤ U j) (σ : Perm β) :
    ordinary R v e σ = parts R (Prod.snd ∘ v ∘ σ - chamberShift (-c) r) := by
  apply Prod.ext <;> funext i <;>
    simp only [ordinary,parts,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.sub_apply,
      upper_shift R v e he,lower_shift R v e ha,Function.comp_apply] <;> omega

end Upq.Aq.Pf.Refine
end
