import Upq.Aq.BlockDenominator
import Upq.Aq.LeviOrder
import Upq.Aq.WeylRefinement

/-! # The Levi denominator in the compact weight coordinates -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine
open WeylTensor
variable {α β : Type} {n q : ℕ} (R : α ⊕ Fin q ≃ β)

/-- Restriction of a weight to the two compact factors. -/
def parts : (β → ℤ) →+ Weight α q where
  toFun a := (fun i ↦ a (R (.inl i)),fun j ↦ a (R (.inr j)))
  map_zero' := rfl
  map_add' _ _ := rfl

def inParts : RingOf β →+* Formal α q :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ (parts R)).comp
    (AddMonoidAlgebra.mapRingHom (β → ℤ) (Int.castRingHom ℂ))

theorem inParts_single (a : β → ℤ) (x : ℤ) :
    inParts R (AddMonoidAlgebra.single a x) =
      AddMonoidAlgebra.single (parts R a) (x:ℂ) := by simp [inParts]

private def fromRow (τ : Fin n ≃ β) : CompactCharacter.Polynomial n →+* Formal α q :=
  AddMonoidAlgebra.mapDomainRingHom ℂ ((parts R).comp
    (show Angular.Weight n →+ (β → ℤ) from ⟨⟨fun a ↦ a ∘ τ.symm,rfl⟩,fun _ _ ↦ rfl⟩))

private theorem fromRow_single (τ : Fin n ≃ β) (a : Angular.Weight n) (x : ℂ) :
    fromRow R τ (AddMonoidAlgebra.single a x) =
      AddMonoidAlgebra.single (parts R (a ∘ τ.symm)) x := by simp [fromRow]

variable [Fintype β] [DecidableEq β] (c r : β → ℤ)

def leviProduct : Formal α q :=
  ∏ i, ∏ j, if r j < r i ∧ c i = c j then
    1 - monomial (parts R (basic j - basic i)) else 1

private theorem product_formula (τ : Fin n ≃ β)
    (ht : ∀ i j, j < i → c (τ i) < c (τ j) ∨ c (τ i) = c (τ j) ∧ r (τ i) < r (τ j)) :
    leviProduct R c r =
      fromRow R τ (∏ a ∈ CompactCharacter.positive n,
        if c (τ a.1) = c (τ a.2) then CompactCharacter.factor a else 1) := by
  have h (i j : Fin n) (hc : c (τ i) = c (τ j)) : r (τ j) < r (τ i) ↔ i < j := by
    constructor
    · intro hij
      rcases lt_trichotomy i j with hl|rfl|hl
      · exact hl
      · exact (lt_irrefl _ hij).elim
      · exact (not_lt.mpr hij.le ((ht i j hl).resolve_left hc.not_lt).2).elim
    exact fun l ↦ ((ht j i l).resolve_left hc.le.not_gt).2
  have he (i j : Fin n) : (Angular.box j - Angular.box i) ∘ τ.symm = basic (τ j) - basic (τ i) := by
    ext k
    simp [Angular.box,basic,τ.symm_apply_eq]
  rw [leviProduct,CompactCharacter.positive,prod_filter,Fintype.prod_prod_type,map_prod]
  symm
  refine Fintype.prod_equiv τ _ _ fun i ↦ ?_
  rw [map_prod]
  refine Fintype.prod_equiv τ _ _ fun j ↦ ?_
  by_cases hc : c (τ i) = c (τ j)
  · simp only [hc,if_true,and_true,h i j hc,apply_ite (fromRow R τ),map_one,
      CompactCharacter.factor,map_sub,CompactCharacter.exp,fromRow_single,he,monomial]
  simp [hc]

private theorem sum_formula (τ : Fin n ≃ β)
    (hs : ∀ i, chamberShift c r (τ i) = (n:ℤ) - 1 - i.val) :
    fromRow R τ (∑ σ : Perm (Fin n), if ∀ i, c (τ (σ i)) = c (τ i) then
      AddMonoidAlgebra.single (CompactCharacter.shift σ) ((σ.sign:ℤ):ℂ) else 0) =
      inParts R (WeylTensor.numerator c (chamberShift c r)) *
        monomial (parts R (-chamberShift c r)) := by
  rw [WeylTensor.numerator,map_sum,map_sum,sum_mul]
  apply Fintype.sum_equiv τ.permCongr
  intro σ
  have hm : (∀ i, c (τ.permCongr σ i) = c i) ↔ ∀ i, c (τ (σ i)) = c (τ i) := by
    rw [← τ.forall_congr_right]
    simp
  have ht : CompactCharacter.shift σ ∘ τ.symm =
      chamberShift c r ∘ τ.permCongr σ + -chamberShift c r := by
    funext i
    obtain ⟨i,rfl⟩ := τ.surjective i
    simp only [Function.comp_apply,Pi.add_apply,Pi.neg_apply,τ.symm_apply_apply,permCongr_apply,
      hs,CompactCharacter.shift,Pi.sub_apply,CompactCharacter.positions]
    ring
  simp only [hm]
  split
  · rw [fromRow_single,inParts_single,monomial,AddMonoidAlgebra.single_mul_single,mul_one,
      Perm.sign_permCongr,ht,map_add]
  rw [map_zero,map_zero,zero_mul]

theorem levi_product (e : β ≃ Fin n) (hr : chamber c r r) :
    leviProduct R c r = inParts R (WeylTensor.numerator c (chamberShift c r)) *
        monomial (parts R (-chamberShift c r)) := by
  obtain ⟨τ,ht,hs⟩ := arrange e hr
  let b := c ∘ τ
  have hb : Antitone b := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|h
    · exact le_rfl
    exact (ht j i h).elim le_of_lt (fun e ↦ e.1.le)
  exact (product_formula R c r τ ht).trans
    ((congrArg (fromRow R τ) (CompactCharacter.levi_denominator b hb)).trans
      (sum_formula R c r τ hs))

end Upq.Aq.Pf.Refine
end
