import Upq.GridVanishing

/-! # A highest polynomial has a term without the excess column -/

noncomputable section
open MvPolynomial Finset
namespace Upq.Oscillator.Grid

variable {σ α β : Type}
open Classical


variable {p q r s : ℕ} [Fintype α] [Fintype β]

theorem omit_column (x : α → Index p q) (y : β → Index p q)
    (w : α → Index r s) (j : Index r s)
    (hx : Function.Injective x) (hy : ∀ a b, x a ≠ y b)
    (hw : Function.Injective w) (hj : ∀ a, w a ≠ j)
    {f : Poly p q r s} (hf : f ≠ 0)
    (he : ∀ i, (∑ a, move (x a,w i) (x a,j) f) = ∑ b, move (y b,j) (y b,w i) f) :
    ∃ m ∈ f.support, ∀ a, m (x a,j) = 0 := by
  let u (a : α) := (x a,j)
  let z (i a : α) := (x a,w i)
  let Δ := restrictZero u
  let H (g : Poly p q r s) := ∀ i, (∑ a, move (z i a) (u a) g) = ∑ b, move (y b,j) (y b,w i) g
  have hz : Function.Injective (Function.uncurry z) := by
    intro l k h
    exact Prod.ext (hw (congrArg Prod.snd h)) (hx (congrArg Prod.fst h))
  have hz' (i a) : z i a ∉ Set.range u := by
    rintro ⟨k,h⟩
    exact hj i (congrArg Prod.snd h.symm)
  have h' (b l) : (y b,l) ∉ Set.range u := by
    rintro ⟨k,h⟩
    exact hy k b (congrArg Prod.fst h)
  by_contra! hn
  refine hf (vanishing u (fun g ↦ H g ∧ Δ g = 0) (fun _ h ↦ h.2) ?_
    ⟨he,restricted_zero.mpr hn⟩)
  rintro g ⟨hg,hg'⟩ a
  constructor
  · intro i
    have hd (v t : Slot p q r s) (h : v ∉ Set.range u) :
        move v t (pderiv (u a) g) = pderiv (u a) (move v t g) := by
      have hne : v ≠ u a := fun e ↦ h ⟨a,e.symm⟩
      rw [move,move,pderiv_mul,pderiv_X_of_ne hne,commute,zero_mul,zero_add]
    simp only [hd _ _ (hz' i _),hd _ _ (h' _ _),← map_sum]
    rw [hg i]
  · refine independent_variables z hz (fun b ↦ Δ (pderiv (u b) g)) ?_ a
    intro i
    have e := congrArg Δ (hg i)
    simp only [Δ,move,map_sum,map_mul,restrictZero_X (hz' i _),restrictZero_pderiv (h' _ _)] at e
    rw [e]
    change restrictZero u g = 0 at hg'
    simp [hg']

end Upq.Oscillator.Grid
end
