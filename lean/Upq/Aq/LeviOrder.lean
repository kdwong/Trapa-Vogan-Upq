import Upq.Aq.LeviPlaces

/-! # Ordering the full infinitesimal character of a Levi module -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α : Type} [Fintype α] {n : ℕ} {c r : α → ℤ}

theorem arrange (e : α ≃ Fin n) (hr : chamber c r r) :
    ∃ τ : Fin n ≃ α, (∀ i j, j < i → c (τ i) < c (τ j) ∨
      c (τ i) = c (τ j) ∧ r (τ i) < r (τ j)) ∧
      ∀ i, chamberShift c r (τ i) = (n:ℤ) - 1 - i.val := by
  let f : α → ℤ ×ₗ ℤ := fun i ↦ toLex (c i,r i)
  have hi : Function.Injective f := toLex.injective.comp hr.1
  let g := fun i ↦ OrderDual.toDual (f (e.symm i))
  let σ := Tuple.sort g
  let τ := σ.trans e.symm
  have hs : StrictAnti (fun i ↦ f (τ i)) :=
    (Tuple.monotone_sort g).strictMono_of_injective
      (OrderDual.toDual.injective.comp (hi.comp τ.injective))
  have h (a b) : f a < f b ↔ c a < c b ∨ c a = c b ∧ r a < r b := Prod.Lex.lt_iff
  refine ⟨τ,fun i j hij ↦ (h _ _).mp (hs hij),fun i ↦ ?_⟩
  let U := univ.filter fun a ↦ c a < c (τ i) ∨ c a = c (τ i) ∧ r a < r (τ i)
  have he : U.card = (Ioi i).card := by
    symm
    refine card_bij' (fun j _ ↦ τ j) (fun a _ ↦ τ.symm a) ?_ ?_ (fun _ _ ↦ τ.symm_apply_apply _)
      (fun _ _ ↦ τ.apply_symm_apply _)
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(h _ _).mp (hs (mem_Ioi.mp hj))⟩
    intro a ha
    rw [mem_Ioi,← hs.lt_iff_gt,τ.apply_symm_apply]
    exact (h _ _).mpr (mem_filter.mp ha).2
  change (U.card:ℤ) = _
  rw [he,Fin.card_Ioi]
  omega

end Upq.Aq.Pf.WeylTensor
end
