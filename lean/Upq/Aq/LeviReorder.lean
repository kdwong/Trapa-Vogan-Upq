import Upq.Aq.OrdinaryCharacter

/-! # Weyl characters for a prescribed order on the Levi slots -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine
open WeylTensor
variable {α β : Type} {p q n : ℕ} {G : UnitaryPair p q} {J : Columns}
  [Fintype β] (v : β → Cell)

theorem reorder (u : β ≃ Fin n) (r : β → ℤ) (hr : chamber (Prod.fst ∘ v) r r)
    (hn : (enum v).Nodup) :
    ∃ π : Perm β, preserves v π ∧ chamber (Prod.fst ∘ v) r (Prod.snd ∘ v ∘ π) :=
  regular_order v u r hr hn

variable [Fintype α] [DecidableEq α] [DecidableEq β] (R : α ⊕ Fin q ≃ β) (e : α ≃ Fin p)
local notation "U" => aboveSlots R v
local notation "D" => belowSlots R v
local notation "C₀" => (Prod.fst ∘ v)
local notation "r" => priority R e

omit [DecidableEq α] in
private theorem numerator_in_parts (ha : Monotone D) (he : ∀ i j, e i ≤ e j → U i ≤ U j)
    (π : Perm β) :
    inParts R (WeylTensor.numerator C₀ (Prod.snd ∘ v ∘ π)) *
      monomial (parts R (-chamberShift (-C₀) r)) = numerator R v e π := by
  rw [WeylTensor.numerator,numerator,map_sum,sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  by_cases h : preserves v σ
  · have h' : ∀ i, C₀ (σ i) = C₀ i := h
    rw [if_pos h,if_pos h',inParts_single,monomial,AddMonoidAlgebra.single_mul_single,mul_one,
      ← map_add,ordinary_eq R v e ha he]
    rfl
  have h' : ¬∀ i, C₀ (σ i) = C₀ i := h
  rw [if_neg h,if_neg h',map_zero,zero_mul]

set_option maxHeartbeats 700000 in
theorem weyl_basis (P : Parabolic G J) (u : β ≃ Fin (p+q)) (Z : Representations.{0} P.pair)
    {s : Type} [Fintype s] (b : Module.Basis s ℂ Z.V) (w : s → β → ℤ)
    (hw : ∀ i j, Z.action (P.diagonal (u i)) (b j) = (w j i:ℂ) • b j)
    (hc : ∀ i, ((P.layout.block (u i)).val : ℤ) = (v i).1)
    (ha : Monotone D) (he : ∀ i j, e i ≤ e j → U i ≤ U j)
    (π : Perm β) (hp : preserves v π)
    (hχ : shiftedCharacter P u C₀ r Z = WeylTensor.numerator C₀ (Prod.snd ∘ v ∘ π)) :
    Weyl R v e π (enum (parts R ∘ w)) := by
  refine ⟨hp,?_⟩
  rw [ordinary_character P u Z b w R (c := C₀) hc r hw]
  have h := (compact_mixed R e C₀).symm.trans (levi_product R C₀ r u (priority_chamber R e C₀))
  change compact U D e * mixed (internal U D) = _ at h
  rw [h,mul_mul_mul_comm,← map_mul,← monomial_add,← map_add,← shiftedCharacter,hχ,
    show chamberShift C₀ r - chamberShift (-C₀) r + -chamberShift C₀ r = -chamberShift (-C₀) r by abel]
  exact numerator_in_parts v R e ha he π

end Upq.Aq.Pf.Refine
end
