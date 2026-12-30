import Upq.Aq.WeylFactors
import Upq.Aq.CompactFormula
import Upq.Aq.CompactNumerator

/-! # The ordinary finite-dimensional Levi character formula in the group algebra -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine
variable {p q : ℕ} {G : UnitaryPair p q}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable (P : Laurent q) (C : α → ℤ) (B : Fin q → ℤ)
  (Y : Torus q) (b : α → ℤ)
variable (R : α ⊕ Fin q ≃ β) (v : β → Cell) (e : α ≃ Fin p)
local notation "U" => aboveSlots R v
local notation "D" => belowSlots R v

/-- Upper and lower compact Weyl shifts in the chosen orders. -/
def delta : Weight α q :=
  (fun i ↦ p-1-((e i).val:ℤ),fun j ↦ q-1-(j.val:ℤ))

def basic (i : α) : α → ℤ := fun j ↦ if j = i then 1 else 0

/-- The product over the two sets of compact positive roots of the Levi. -/
def compact : Formal α q :=
  (∏ a ∈ (univ.filter fun a : α × α ↦ e a.1 < e a.2 ∧ C a.1 = C a.2),
    (1 - AddMonoidAlgebra.single (basic a.2 - basic a.1,0) (1:ℂ))) *
  (∏ a ∈ (univ.filter fun a : Fin q × Fin q ↦ a.1 < a.2 ∧ B a.1 = B a.2),
    (1 - AddMonoidAlgebra.single (0,basic a.2 - basic a.1) (1:ℂ)))

/-- In the refined order the upper slots precede the lower slots
in a column. Subtract the number of slots that follow the given slot. -/
def ordinary (σ : Perm β) : Weight α q :=
  (fun i ↦ (v (σ (R (.inl i)))).2 + 1 - ((p:ℤ)+q) +
      ((e i).val + (univ.filter fun j ↦ D j < U i).card : ℕ),
    fun j ↦ (v (σ (R (.inr j)))).2 + 1 - ((p:ℤ)+q) +
      (j.val + (univ.filter fun i ↦ U i ≤ D j).card : ℕ))

def monomial (w : Weight α q) : Formal α q := AddMonoidAlgebra.single w 1

def character (weights : Multiset (Weight α q)) : Formal α q :=
  (weights.map monomial).sum

def numerator (π : Perm β) : Formal α q :=
  ∑ σ : Perm β, if preserves v σ then
    AddMonoidAlgebra.single (ordinary R v e (π * σ)) (ε σ) else 0

/-- Choose the permutation putting the restored entries in highest
weight order. The denominator includes every positive root of the Levi. -/
def Weyl (π : Perm β) (weights : Multiset (Weight α q)) : Prop :=
  preserves v π ∧
    character weights * (compact U D e * mixed (internal U D)) = numerator R v e π

omit [DecidableEq α] in
theorem reindex {π : Perm β} (h : preserves v π) :
    numerator R v e π = ∑ σ : Perm β, if preserves v σ then
      AddMonoidAlgebra.single (ordinary R v e σ) (ε π * ε σ) else 0 := by
  unfold numerator
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ ↦ ?_
  have hp : preserves v (π * σ) ↔ preserves v σ := by
    unfold preserves at h ⊢
    simp only [Perm.mul_apply,h]
  simp only [Equiv.coe_mulLeft,hp,ε_mul,← mul_assoc,ε_sq,one_mul]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem unshift (σ : Perm β) :
    ordinary R v e σ + delta (q := q) e =
      (fun i ↦ (v (σ (R (.inl i)))).2 - q + (univ.filter fun j ↦ D j < U i).card,
        fun j ↦ (v (σ (R (.inr j)))).2 - Fintype.card α +
          (univ.filter fun i ↦ U i ≤ D j).card) := by
  have hc : Fintype.card α = p := Fintype.card_congr e |>.trans (Fintype.card_fin p)
  apply Prod.ext <;> funext i <;> simp only [ordinary,delta,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,hc] <;> omega

section
/-! ## Refining the Levi character to a sum over slots -/

variable {π : Perm β} {W : Multiset (Weight α q)}

def shifted (W : Multiset (Weight α q)) :=
  character W * compact C B e * monomial (delta (q := q) e)

theorem shifted_weyl (h : Weyl R v e π W) :
    shifted U D e W * mixed (internal U D) =
      ∑ σ : Perm β, if preserves v σ then
        AddMonoidAlgebra.single (ordinary R v e σ + delta (q := q) e) (ε π * ε σ)
        else 0 := by
  rw [shifted,mul_right_comm,mul_assoc (character W),h.2,reindex R v e h.1,sum_mul]
  apply sum_congr rfl
  intro σ _
  split
  · rw [monomial,AddMonoidAlgebra.single_mul_single,mul_one]
  rw [zero_mul]

omit [Fintype β] [DecidableEq β] in
theorem on_monomial (σ : Perm β) :
    value P U D Y b (internal U D) (ordinary R v e σ + delta (q := q) e) =
      Contours.numerator U D
        (fun i ↦ (v (σ (R (.inl i)))).2) (fun j ↦ (v (σ (R (.inr j)))).2) P b Y := by
  simp only [unshift,value,row,rational,active,Contours.numerator]

/-- Expand the character times the compact denominator and the determinant
and symmetric algebra of the outer noncompact radical. Each term now
uses just the Laurent expansion attached to its row. -/
theorem refined (h : Weyl R v e π W) :
    coefficient P U D Y b ∅ (shifted U D e W) =
      ε π * ∑ σ : Perm β, if preserves v σ then
        ε σ * Contours.numerator U D
          (fun i ↦ (v (σ (R (.inl i)))).2) (fun j ↦ (v (σ (R (.inr j)))).2) P b Y else 0 := by
  rw [cancel,shifted_weyl R v e h,map_sum,mul_sum]
  apply sum_congr rfl
  intro σ _
  split
  · rw [single,on_monomial,mul_assoc]
  rw [map_zero,mul_zero]
end

end Upq.Aq.Pf.Refine

end
