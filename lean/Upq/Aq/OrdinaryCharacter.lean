import Upq.Aq.LeviShift
import Upq.Aq.LeviTensor

/-! # Removing the determinant twist from the normalized Levi character -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine
open WeylTensor
variable {α β : Type} {p q : ℕ} {G : UnitaryPair p q} {J : Columns} (P : Parabolic G J)
  (u : β ≃ Fin (p+q)) [Fintype β] {c : β → ℤ}

private theorem count_shift (r : β → ℤ) (i : β) :
    chamberShift c r i =
      ((univ.filter fun j ↦ c j < c i).card : ℤ) +
      (univ.filter fun j ↦ c j = c i ∧ r j < r i).card := by
  rw [chamberShift,← Nat.cast_add,← card_union_of_disjoint]
  · congr 2
    ext j
    simp
  refine disjoint_left.mpr fun j h h' ↦ ?_
  exact (mem_filter.mp h).2.ne (mem_filter.mp h').2.1

theorem determinant_shift (hc : ∀ i, ((P.layout.block (u i)).val : ℤ) = c i)
    (r : β → ℤ) (i : β) :
    chamberShift (-c) r i - chamberShift c r i = detWeight J (P.layout.block (u i)) := by
  have h (f : Fin J.length → Prop) [DecidablePred f] :
      (univ.filter fun j ↦ f (P.layout.block (u j))).card =
        (univ.filter fun j ↦ f (P.layout.block j)).card := by
    simp only [card_filter]
    exact u.sum_comp (fun j ↦ if f (P.layout.block j) then (1:ℕ) else 0)
  rw [count_shift,count_shift,detWeight,← P.layout.later,← P.layout.earlier,
    ← h (fun a ↦ P.layout.block (u i) < a),← h (fun a ↦ a < P.layout.block (u i))]
  simp only [Pi.neg_apply,neg_lt_neg_iff,neg_inj,← hc,Nat.cast_lt,Fin.lt_def]
  abel

variable (Z : Representations.{0} P.pair) {s : Type} [Fintype s]
  (b : Module.Basis s ℂ Z.V) (w : s → β → ℤ)

variable (R : α ⊕ Fin q ≃ β)

theorem monomial_add (a b : Weight α q) : monomial (a+b) = monomial a * monomial b := by
  simp [monomial,AddMonoidAlgebra.single_mul_single]

theorem ordinary_character (hc : ∀ i, ((P.layout.block (u i)).val : ℤ) = c i)
    (r : β → ℤ) (hw : ∀ i j, Z.action (P.diagonal (u i)) (b j) = (w j i:ℂ) • b j) :
    character (enum (parts R ∘ w)) =
      inParts R (WeylTensor.inducing P u Z) * monomial (parts R (chamberShift c r - chamberShift (-c) r)) := by
  let d := fun i ↦ detWeight J (P.layout.block (u i))
  have he := inducing_basis P u Z b w hw
  have hd : chamberShift c r - chamberShift (-c) r = -d := by
    funext i
    dsimp only [d,Pi.sub_apply,Pi.neg_apply]
    rw [← determinant_shift P u hc r,neg_sub]
  rw [he,map_sum,sum_mul,hd,character,enum,Multiset.map_map]
  change (∑ j, monomial (parts R (w j))) = _
  refine sum_congr rfl fun j _ ↦ ?_
  rw [inParts_single,Int.cast_one]
  change _ = monomial _ * monomial _
  rw [← monomial_add,← map_add,add_neg_cancel_right]

end Upq.Aq.Pf.Refine
end
